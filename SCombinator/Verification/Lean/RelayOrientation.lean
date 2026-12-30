import RelayDelta
import RelayInput

/- No exact formula for the size or the width of the ROM is required. -/
namespace Relay.Orientation
open Bare Bare.Tree Growth OutputGuard Input
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
def even (t : Tree) := leaves t % 2 = 0
def bankOK (l : List Tree) := ∀ t ∈ l, even t
theorem atoms : even A ∧ even B ∧ even G := by unfold even; decide
theorem install (u b : Tree) :
    leaves (I u [S,T,D3 b]) = leaves u + leaves b + 12 := by
  simp [I,U,D3,T,leaves]
  omega
theorem closure {u l} (a : even u) (b : bankOK l) : even (op u l) := by
  induction l generalizing u with
  | nil => exact a
  | cons h t ih =>
    apply ih (u:=I u [S,T,D3 h])
    · have h' := b h (by simp)
      unfold even at h' a ⊢
      rw [install]
      omega
    · exact fun z m => b z (List.mem_cons_of_mem _ m)

theorem cat {l r} (a : bankOK l) (b : bankOK r) : bankOK (l++r) := by
  intro t h
  exact (List.mem_append.mp h).elim (a t) (b t)
theorem pairLetters (b : Bool) : bankOK (letters b) := by
  have v : ∀ i, (letters i).all (fun t => decide (leaves t % 2 = 0)) = true := by
    intro i
    cases i <;> simp [letters,tile,mass] <;> decide
  intro t h
  unfold even
  exact of_decide_eq_true ((List.all_eq_true.mp (v b)) t h)
theorem tape (x : List Bool) : bankOK (x.flatMap letters) := by
  induction x with
  | nil => intro t h; cases h
  | cons b x ih =>
    rw [List.flatMap_cons]
    exact cat (pairLetters b) ih

def W := D3 S
def ds := U (app W S)
def bottom (p : Tree) := app ds (U (app (U (app T p)) ds))
theorem baseCount (p : Tree) : leaves (bottom p) = leaves p + 16 := by
  simp [bottom,ds,W,D3,U,T,leaves]
  omega
theorem cellCount (a r : Tree) : leaves (cell a r) = leaves a + leaves r + 6 := by
  simp [cell,D3,U,T,leaves]
  omega
theorem startCount (p r : Tree) : leaves (Boot.seed p r) = leaves p + leaves r + 45 := by
  have m : leaves (Boot.marker 0) = 31 := by decide
  simp only [Boot.seed,BinaryShell.program,BinaryShell.top,BinaryShell.A,
     BinaryShell.data,leaves,m,F,T]
  omega
theorem loadEven (l : List Tree) (r : Tree) (a : bankOK l) :
    leaves (load l r) % 2 = leaves r % 2 := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    have h := a t (by simp)
    have v := ih (fun z k => a z (List.mem_cons_of_mem _ k))
    change leaves (cell t (load l r)) % 2 = _
    rw [cellCount]
    unfold even at h
    omega
theorem allPrograms (p : Tree) (l : List Tree) (a : bankOK l) :
    Delta.odd (Boot.seed p (load l (bottom p))) = true := by
  have e := loadEven l (bottom p) a
  rw [baseCount] at e
  have h : leaves (Boot.seed p (load l (bottom p))) % 2 = 1 := by rw [startCount]; omega
  simp [Delta.odd,Delta.bit,h]
theorem allData (p : Tree) (front rear : List Tree) (x : List Bool)
    (a : bankOK front) (b : bankOK rear) :
    Delta.odd (Input.seed ⟨p,front,load rear (bottom p)⟩ x) = true := by
  have h := allPrograms p ((front ++ x.flatMap letters) ++ rear) (cat (cat a (tape x)) b)
  simpa only [Input.seed,rhs,bank,load,List.foldr_append] using h

#print axioms Relay.Orientation.atoms
#print axioms Relay.Orientation.install
#print axioms Relay.Orientation.closure
#print axioms Relay.Orientation.pairLetters
#print axioms Relay.Orientation.startCount
#print axioms Relay.Orientation.allPrograms
#print axioms Relay.Orientation.allData
end Relay.Orientation
