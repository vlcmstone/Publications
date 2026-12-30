import BeaconInner
import ExactTree
namespace PersistentEmulation
open Bare Bare.Tree Free Beacon Interfaces
def accept (t : Tree) := detect t = .yes
theorem full {n} (T : Tape.TM n) (p : Fin n) (x y : List Bool) :
 let u := Beacon.seed T p x
 let R := LogProof.Result T (Contract.input p (ReadoutH.frame x))
 SizeH.nodes u = ExactTree.count T p x + 24 ∧
 (R y ↔ ∃ i t, orbit u i = some t ∧ accept t ∧ stream t = y) ∧
 (R y ↔ ∃ i t, LeftmostH.iter u i = some t ∧ accept t ∧ stream t = y) ∧
 (R y ↔ ∃ t, Path u t ∧ accept t ∧ stream t = y) ∧
 (∀ t z, Path u t → accept t → Path t z →
   accept z ∧ stream z = stream t ∧ R (stream t)) ∧
 (∀ f : Nat → Tree, f 0 = u → Fair f →
   (R y ↔ ∃ j, ∀ k, j ≤ k → accept (f k) ∧ stream (f k) = y)) ∧
 (R y ↔ ∃ j, ∀ k, j ≤ k → accept (rounds u k) ∧ stream (rounds u k) = y) ∧
 (R y → ∃ i t, orbit u i = some t ∧ D t = .yes ∧ accept t ∧ stream t = y ∧
  (∀ j, j<i → ∀ v, orbit u j = some v → ¬ accept v ∧ fast v ≠ true)) ∧
 (∀ i, ¬ accept (BeaconInner.rounds u i) ∧ Inner.pi (BeaconInner.rounds u i) ≠ none) ∧
 (∃ f : Nat → Tree, f 0 = u ∧ ∀ i, LeftmostH.Step (f i) (f (i+1)) ∧ ¬ accept (f i)) := by
 dsimp only
 simp only [accept,Beacon.correct,← exactRead,Ne,event]
 obtain ⟨a,b,c,d⟩ := Beacon.unified T p x y
 exact ⟨by rw [BeaconCost.exactSize,ExactTree.square],a,b,c,d,
    Beacon.fair T p x y,Beacon.parallel T p x y,
    fun r => ((Beacon.certified T p x).1 _ r).event,
    BeaconInner.misses T p x,BeaconInner.endless T p x⟩
#print axioms full
end PersistentEmulation
