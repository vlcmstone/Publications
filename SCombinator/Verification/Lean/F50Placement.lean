import F50Birth

/- Constructor verification for Birth.Track. The candidate is fixed throughout
   construction, so each stamp must belong to this bank. -/
namespace Fixed50.Placement
open Bare Bare.Tree OutputGuard Relay Input
open Fixed50.Birth (Track Owner)

set_option maxHeartbeats 800000
set_option maxRecDepth 8192
variable {x y z : Tree} {l r : List Tree}
def Initial (x : Tree) := Track (fun _ _ => False) x
def OK (x : Tree) := Initial x ∧ (∀ i, x ≠ Boot.key i) ∧ (∀ i, x ≠ Boot.marker i)
def All (l : List Tree) := ∀ t ∈ l, OK t
theorem join (h : OK x) (g : OK y) : Initial (app x y) :=
  ⟨h.1,g.1,fun i e => (g.2.2 i e).elim,fun i e => (h.2.2 i e).elim⟩
theorem wrap (h : OK x) (g : OK y) (k : ∀ i, app x y ≠ Boot.key i) : OK (app x y) :=
  ⟨join h g,k,fun i e => g.2.1 i (app.inj e).2⟩
theorem appOK (h : OK x) (g : OK y) (n : y ≠ S) : OK (app x y) :=
  wrap h g (fun _ e => n (app.inj e).2)
@[simp] theorem atom : OK S := ⟨True.intro,⟨(by intro i e; cases e),by intro i e; cases e⟩⟩
theorem unary (h : OK x) : OK (U x) := wrap atom h (by intro i e; cases e)
theorem pair (h : OK x) (g : OK y) (n : y = S → ∀ i, x ≠ Markers.Build.core i) :
    OK (app (U x) y) :=
  wrap (unary h) g (fun i p => n (app.inj p).2 i (app.inj (app.inj p).1).2)
@[simp] theorem tee : OK T := unary atom
@[simp] theorem eff : OK F :=
  pair atom atom (by simp [Markers.Build.core])
@[simp] theorem aa : OK A := appOK (unary eff) tee (by simp [T])
theorem base : OK baseTree := by
  refine pair ?_ atom ?_
  · exact pair tee atom (by simp [Markers.Build.core,T])
  · intro _ i
    rw [Markers.Build.core,Nat.add_comm]
    simp [Boot.tower,T]
@[simp] theorem empty : All [] := by intro x e; cases e
@[simp] theorem cons : All (x::l) ↔ OK x ∧ All l := by simp [All]
@[simp] theorem cat : All (l++r) ↔ All l ∧ All r := by
  constructor
  · intro h
    exact ⟨fun _ e => h _ (List.mem_append.mpr (.inl e)),
      fun _ e => h _ (List.mem_append.mpr (.inr e))⟩
  · rintro ⟨a,b⟩ t e
    exact (List.mem_append.mp e).elim (a t) (b t)
theorem reps (h : OK x) (n : Nat) : All (List.replicate n x) := by
  induction n with
  | zero => exact empty
  | succ n ih => rw [List.replicate_succ]; exact cons.mpr ⟨h,ih⟩
theorem triple (h : OK x) : OK (D3 x) := unary (unary (unary h))
theorem inst (h : OK x) (p : All l) : OK (I x l) := by
  induction l with
  | nil => exact h
  | cons y l ih =>
    obtain ⟨k,g⟩ := cons.mp p
    exact pair (unary (ih g)) k (by simp [U,Markers.Build.core])
@[simp] theorem bb : OK B := inst base (by simp [triple atom])
@[simp] theorem gg : OK G := inst base (by simp [unary eff])
theorem make (h : OK x) (p : All l) : OK (op x l) := by
  induction l generalizing x with
  | nil => exact h
  | cons y l ih =>
    obtain ⟨k,g⟩ := cons.mp p
    exact ih (inst h (by simp [triple k] : All [S,T,D3 y])) g
theorem same (h : OK x) (n : Nat) : All (mass x n) := by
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
theorem loadOK (h : OK x) (p : All l) : OK (load l x) := by
  induction l with
  | nil => exact h
  | cons y l ih =>
    obtain ⟨k,g⟩ := cons.mp p
    exact appOK (triple k) (appOK tee (unary (ih g)) (by simp)) (by simp)

theorem tower (n : Nat) : OK (Boot.tower n) := by
  induction n with
  | zero => exact atom
  | succ n h => exact unary h


theorem bare (i : Nat) : Initial (Boot.marker i) := by
  have ci : OK (Markers.Build.core i) := by
    apply pair (tower (25+i)) atom
    intro _ j
    rw [Nat.add_comm 25 i]
    simp [Boot.tower,Markers.Build.core]
  exact ⟨atom.1,join (unary ci) atom,(by intro j e; cases e),by intro j e; cases e⟩

theorem marked (h : OK x) (i : Nat) (k : Owner i (U x)) :
    OK (app (U x) (Boot.marker i)) := by
  refine ⟨⟨(unary h).1,bare i,?_,fun j e => ((unary h).2.2 j e).elim⟩,
    ⟨(by intro j e; cases e),by intro j e; cases e⟩⟩
  intro j eq
  cases Markers.distinct.mp eq
  exact k

theorem tag (b : Bool) : OK (Lock.tag b) := by
  have k : OK (Lock.core b) := by
    cases b
    · exact eff
    · exact pair (unary tee) atom (by simp [Markers.Build.core])
  exact unary (wrap (unary k) atom (fun i e =>
    Boot.separate i b (congrArg U e.symm)))
theorem stop : OK (app J Beacon.flag) := by
  have m : OK M := wrap eff atom (by intro i e; cases e)
  exact appOK (appOK (appOK m eff (by simp [F])) eff (by simp [F]))
    (tag false) (by simp [Beacon.flag,Lock.tag])
theorem bottom (h : OK x) (n : x ≠ S) : OK (Orientation.bottom x) := by
  have d : OK Orientation.ds := unary
    (pair (unary tee) atom (by simp [U,Markers.Build.core]))
  exact appOK d (unary (appOK (unary (appOK tee h n)) d
    (by simp [Orientation.ds,U]))) (by simp [U])

#print axioms Fixed50.Placement.inst
#print axioms Fixed50.Placement.loadOK
#print axioms Fixed50.Placement.bare
#print axioms Fixed50.Placement.marked
#print axioms Fixed50.Placement.stop
end Fixed50.Placement
