import RelayBirth

/- Constructor verification for Birth.Track. The version is fixed throughout
   construction, so each stamp must belong to a row of this version. -/
namespace Relay.Placement
open Bare Bare.Tree OutputGuard Input Birth

set_option maxHeartbeats 800000
set_option maxRecDepth 8192
variable {V : Blocks.Version} {x y z : Tree} {l r : List Tree}
def Initial (V : Blocks.Version) (x : Tree) := Track V (fun _ _ => False) x
def OK (V : Blocks.Version) (x : Tree) := Initial V x ∧ (∀ i, x ≠ Boot.key i) ∧ (∀ i, x ≠ Boot.marker i)
def All (V : Blocks.Version) (l : List Tree) := ∀ t ∈ l, OK V t
theorem join (h : OK V x) (g : OK V y) : Initial V (app x y) :=
  ⟨h.1,g.1,fun i e => (g.2.2 i e).elim,fun i e => (h.2.2 i e).elim⟩
theorem wrap (h : OK V x) (g : OK V y) (k : ∀ i, app x y ≠ Boot.key i) : OK V (app x y) :=
  ⟨join h g,k,fun i e => g.2.1 i (app.inj e).2⟩
theorem appOK (h : OK V x) (g : OK V y) (n : y ≠ S) : OK V (app x y) :=
  wrap h g (fun _ e => n (app.inj e).2)
@[simp] theorem atom : OK V S := ⟨True.intro,⟨(by intro i e; cases e),by intro i e; cases e⟩⟩
theorem unary (h : OK V x) : OK V (U x) := wrap atom h (by intro i e; cases e)
theorem pair (h : OK V x) (g : OK V y) (n : y = S → ∀ i, x ≠ Markers.Build.core i) :
    OK V (app (U x) y) :=
  wrap (unary h) g (fun i p => n (app.inj p).2 i (app.inj (app.inj p).1).2)
@[simp] theorem tee : OK V T := unary atom
@[simp] theorem eff : OK V F :=
  pair atom atom (by simp [Markers.Build.core])
@[simp] theorem aa : OK V A := appOK (unary eff) tee (by simp [T])
theorem base : OK V baseTree := by
  refine pair ?_ atom ?_
  · exact pair tee atom (by simp [Markers.Build.core,T])
  · intro _ i
    rw [Markers.Build.core,Nat.add_comm]
    simp [Boot.tower,T]
@[simp] theorem empty : All V [] := by intro x e; cases e
@[simp] theorem cons : All V (x::l) ↔ OK V x ∧ All V l := by simp [All]
@[simp] theorem cat : All V (l++r) ↔ All V l ∧ All V r := by
  constructor
  · intro h
    exact ⟨fun _ e => h _ (List.mem_append.mpr (.inl e)),
      fun _ e => h _ (List.mem_append.mpr (.inr e))⟩
  · rintro ⟨a,b⟩ t e
    exact (List.mem_append.mp e).elim (a t) (b t)
theorem reps (h : OK V x) (n : Nat) : All V (List.replicate n x) := by
  induction n with
  | zero => exact empty
  | succ n ih => rw [List.replicate_succ]; exact cons.mpr ⟨h,ih⟩
theorem triple (h : OK V x) : OK V (D3 x) := unary (unary (unary h))
theorem inst (h : OK V x) (p : All V l) : OK V (I x l) := by
  induction l with
  | nil => exact h
  | cons y l ih =>
    obtain ⟨k,g⟩ := cons.mp p
    exact pair (unary (ih g)) k (by simp [U,Markers.Build.core])
@[simp] theorem bb : OK V B := inst base (by simp [triple atom])
@[simp] theorem gg : OK V G := inst base (by simp [unary eff])
theorem make (h : OK V x) (p : All V l) : OK V (op x l) := by
  induction l generalizing x with
  | nil => exact h
  | cons y l ih =>
    obtain ⟨k,g⟩ := cons.mp p
    exact ih (inst h (by simp [triple k] : All V [S,T,D3 y])) g
theorem same (h : OK V x) (n : Nat) : All V (mass x n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rw [mass]; exact empty
    | 1 => rw [mass]; exact cons.mpr ⟨h,empty⟩
    | k+2 =>
      rw [mass]
      split
      · exact cons.mpr ⟨make h (ih _ (by omega)),empty⟩
      · exact cat.mpr ⟨ih _ (by omega),cons.mpr ⟨h,empty⟩⟩
theorem loadOK (h : OK V x) (p : All V l) : OK V (load l x) := by
  induction l with
  | nil => exact h
  | cons y l ih =>
    obtain ⟨k,g⟩ := cons.mp p
    exact appOK (triple k) (appOK tee (unary (ih g)) (by simp)) (by simp)

theorem tower (n : Nat) : OK V (Boot.tower n) := by
  induction n with
  | zero => exact atom
  | succ n h => exact unary h


theorem bare (i : Nat) : Initial V (Boot.marker i) := by
  have ci : OK V (Markers.Build.core i) := by
    apply pair (tower (25+i)) atom
    intro _ j
    rw [Nat.add_comm 25 i]
    simp [Boot.tower,Markers.Build.core]
  exact ⟨atom.1,join (unary ci) atom,(by intro j e; cases e),by intro j e; cases e⟩

theorem marked (h : OK V x) (i : Nat) (k : Owner V i (U x)) :
    OK V (app (U x) (Boot.marker i)) := by
  refine ⟨⟨(unary h).1,bare i,?_,fun j e => ((unary h).2.2 j e).elim⟩,
    ⟨(by intro j e; cases e),by intro j e; cases e⟩⟩
  intro j eq
  cases Markers.distinct.mp eq
  exact k

theorem tag (b : Bool) : OK V (Lock.tag b) := by
  have k : OK V (Lock.core b) := by
    cases b
    · exact eff
    · exact pair (unary tee) atom (by simp [Markers.Build.core])
  exact unary (wrap (unary k) atom (fun i e =>
    Boot.separate i b (congrArg U e.symm)))
theorem stop : OK V (app J Beacon.flag) := by
  have m : OK V M := wrap eff atom (by intro i e; cases e)
  exact appOK (appOK (appOK m eff (by simp [F])) eff (by simp [F]))
    (tag false) (by simp [Beacon.flag,Lock.tag])
theorem bottom (h : OK V x) (n : x ≠ S) : OK V (Orientation.bottom x) := by
  have d : OK V Orientation.ds := unary
    (pair (unary tee) atom (by simp [U,Markers.Build.core]))
  exact appOK d (unary (appOK (unary (appOK tee h n)) d
    (by simp [Orientation.ds,U]))) (by simp [U])

#print axioms Relay.Placement.inst
#print axioms Relay.Placement.loadOK
#print axioms Relay.Placement.bare
#print axioms Relay.Placement.marked
#print axioms Relay.Placement.stop
end Relay.Placement
