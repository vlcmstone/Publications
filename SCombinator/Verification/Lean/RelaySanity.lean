import RelayMarkers

/- Constructor invariants for the long keys. The induction on data follows
   Relay.Well. Short output tags and long instruction markers are distinct. -/
namespace Relay.Markers.Build
open Bare Bare.Tree OutputGuard Input
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
variable {x y z : Tree} {l r : List Tree}
def core (i : Nat) := app (app S (Boot.tower (25+i))) S
def OK (x : Tree) := safe x ∧ ∀ i, x ≠ Boot.key i
def All (l : List Tree) := ∀ t ∈ l, OK t
theorem appOK (h : OK x) (g : OK y) (n : y ≠ S) : OK (app x y) :=
  ⟨⟨h.1,g.1,fun e => (n e).elim,fun i e => (g.2 i e).elim⟩,
   fun _ e => n (app.inj e).2⟩
@[simp] theorem atom : OK S := ⟨True.intro,by intro i e; cases e⟩
theorem uSafe (h : safe x) : OK (U x) :=
  ⟨⟨atom.1,h,fun _ => Or.inl (by decide),fun _ _ => rfl⟩,by intro i e; cases e⟩
theorem unary (h : OK x) : OK (U x) := uSafe h.1
theorem fine (h : OK x) : safe (app (U x) S) :=
  ⟨(unary h).1,atom.1,fun _ => Or.inl (by simp [LeftmostH.ar,U]),by intro i e; cases e⟩
theorem pair (h : OK x) (g : OK y) (n : y = S → ∀ i, x ≠ core i) :
    OK (app (U x) y) := by
  by_cases e : y = S
  · subst y
    exact ⟨fine h,fun i p => n rfl i (app.inj (app.inj p).1).2⟩
  · exact appOK (unary h) g e
@[simp] theorem tee : OK T := unary atom
@[simp] theorem eff : OK F :=
  pair atom atom (by simp [core])
@[simp] theorem aa : OK A := appOK (unary eff) tee (by simp [T])
theorem base : OK baseTree := by
  refine pair ?_ atom ?_
  · exact pair tee atom (by simp [core,T])
  · intro _ i
    rw [core,Nat.add_comm]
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
    exact pair (unary (ih g)) k (by simp [U,core])
@[simp] theorem bb : OK B := inst base (by simp [triple atom])
@[simp] theorem gg : OK G := inst base (by simp [unary eff])
theorem make (h : OK x) (p : All l) : OK (op x l) := by
  induction l generalizing x with
  | nil => exact h
  | cons y l ih =>
    obtain ⟨k,g⟩ := cons.mp p
    exact ih (inst h (by simp [triple k] : All [S,T,D3 y])) g
theorem makeNe (x : Tree) (n : x ≠ S) (l : List Tree) : op x l ≠ S := by
  induction l generalizing x with
  | nil => exact n
  | cons y l ih => exact ih (I x [S,T,D3 y]) (by intro e; cases e)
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

theorem mark (i : Nat) : OK (Boot.marker i) := by
  apply uSafe (x:=Boot.key i)
  apply fine (x:=core i)
  apply pair (tower (25+i)) atom
  intro _ j
  rw [Nat.add_comm 25 i]
  simp [Boot.tower,core]

theorem tag (b : Bool) : OK (Lock.tag b) := by
  have k : OK (Lock.core b) := by
    cases b
    · exact eff
    · exact pair (unary tee) atom (by simp [core])
  exact uSafe (fine k)
theorem stop : OK (app J Beacon.flag) := by
  have m : OK M :=
    ⟨⟨eff.1,atom.1,fun _ => Or.inr rfl,by intro _ e; cases e⟩,
      by intro i e; cases e⟩
  exact appOK (appOK (appOK m eff (by simp [F])) eff (by simp [F]))
    (tag false) (by simp [Beacon.flag,Lock.tag])
theorem bottom (h : OK x) (n : x ≠ S) : OK (Orientation.bottom x) := by
  have d : OK Orientation.ds := unary
    (pair (unary tee) atom (by simp [U,core]))
  exact appOK d (unary (appOK (unary (appOK tee h n)) d
    (by simp [Orientation.ds,U]))) (by simp [U])
theorem firstArg (p : OK x) (q : OK y) (ny : y ≠ S) : OK (BinaryShell.firstArg x y) :=
  appOK (appOK tee (unary p) (by simp)) (appOK tee q ny) (by simp [BinaryShell.data])


#print axioms Relay.Markers.Build.make
#print axioms Relay.Markers.Build.same
#print axioms Relay.Markers.Build.loadOK
#print axioms Relay.Markers.Build.mark
#print axioms Relay.Markers.Build.tag
#print axioms Relay.Markers.Build.bottom
end Relay.Markers.Build
