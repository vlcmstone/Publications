import RelayClean
import RelayCompile

namespace Relay.Well
open Bare Bare.Tree OutputGuard Input Clean
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {x y z : Tree} {l r : List Tree}
def OK (x : Tree) := Lock.Fit x ∧ shield x
def All (l : List Tree) := ∀ t ∈ l, OK t
theorem good (h : OK x) : Good x := ⟨h.1.1,h.2⟩
theorem appOK (h : OK x) (g : OK y) (n : y ≠ S) : OK (app x y) :=
  ⟨Lock.push h.1 g.1 (fun e => (n e).elim)
    (fun _ e => n (app.inj e).2), h.2, g.2, fun e => (g.1.2.2.2 false e).elim⟩
@[simp] theorem atom : OK S := ⟨Lock.init,True.intro⟩
theorem unary (h : OK x) : OK (U x) :=
  ⟨Lock.unary h.1,atom.2,h.2,fun _ => Or.inl (by decide)⟩
theorem pair (h : OK x) (g : OK y) (n : y = S → ∀ i, x ≠ Lock.core i) :
    OK (app (U x) y) := by
  by_cases e : y = S
  · subst y
    refine ⟨Lock.push (unary h).1 Lock.init (by simp [LeftmostH.ar,U]) ?_,
      (unary h).2,atom.2,fun _ => Or.inl (by simp [LeftmostH.ar,U])⟩
    intro i p
    exact n rfl i (app.inj (app.inj p).1).2
  · exact appOK (unary h) g e
@[simp] theorem tee : OK T := unary atom
@[simp] theorem eff : OK F :=
  pair atom atom (by simp [Lock.core])
@[simp] theorem aa : OK A := appOK (unary eff) tee (by simp [T])
theorem base : OK baseTree := by
  refine pair ?_ atom ?_
  · exact pair tee atom (by simp [Lock.core,T])
  · intro _ i
    cases i <;> simp [Lock.core,T]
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
    exact pair (unary (ih g)) k (by simp [U,Lock.core])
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
  apply unary (x:=Boot.key i)
  refine pair ?_ atom ?_
  · apply pair (tower (25+i)) atom
    intro _ b e
    have d := congrArg LeftmostH.ar e
    rw [Nat.add_comm] at d
    simp [Boot.tower,Lock.core,LeftmostH.ar] at d
  · intro _ b e
    exact Boot.separate i b (congrArg (fun t => U (app (U t) S)) e)
theorem tagShield (b : Bool) : shield (Lock.tag b) := by
  cases b <;> simp [shield,Beacon.flag,Lock.tag,Lock.key,Lock.core,T]
theorem tag (h : OK x) (b : Bool) (k : LeftmostH.ar x < 2 ∨ x = J) :
    OK (app x (Lock.tag b)) := by
  refine ⟨⟨⟨h.1.1,Lock.safeTag b,by simp [Lock.tag],by simp [Lock.tag,Lock.key]⟩,
    h.1.2.2.2,by simp [Lock.tag,Lock.key],?_⟩,h.2,tagShield b,fun _ => k⟩
  intro i e
  have v : Lock.tag b = Lock.key i := (app.inj e).2
  cases v
theorem stop : OK (app J Beacon.flag) := by
  apply tag _ false (.inr rfl)
  exact ⟨Lock.stop,by simp [shield,J,M,F,T,Beacon.flag,Lock.tag,Lock.key]⟩
theorem bottom (h : OK x) (n : x ≠ S) : OK (Orientation.bottom x) := by
  have d : OK Orientation.ds := unary
    (pair (unary tee) atom (by simp [U,Lock.core]))
  exact appOK d (unary (appOK (unary (appOK tee h n)) d
    (by simp [Orientation.ds,U]))) (by simp [U])
theorem firstArg (p : OK x) (q : OK y) (ny : y ≠ S) : OK (BinaryShell.firstArg x y) :=
  appOK (appOK tee (unary p) (by simp)) (appOK tee q ny) (by simp [BinaryShell.data])

#print axioms Relay.Well.make
#print axioms Relay.Well.same
#print axioms Relay.Well.loadOK
#print axioms Relay.Well.mark
#print axioms Relay.Well.tag
#print axioms Relay.Well.bottom
#print axioms Relay.Well.firstArg
end Relay.Well
