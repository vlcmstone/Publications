import F50OffsetLimit
import F50Frames

/- A source-level iff for every table on its first column, and simultaneous correction
   using only the measured parities. The short counterexample is physical. -/
namespace Fixed50.Offset
open Bare Relay Physical
open Fixed50.Observable (state read bits decodeBits)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def Domain := ∀ {n : Nat} (q : Fin n) (M : ROM.Machine n) (z : Word),
    let a := atInput q M z
    ((∀ i, read (state a i) = decodeBits (bits a i)) ↔
      ∀ w, LogProof.Result (M false) (Contract.input q z) w → (w.length-26)%13 < 4) ∧
    (∀ i, read (state a i) = CellStream.decode (bits a i))

def Boundary :=
    (∀ {n : Nat} (q : Fin n) (M : ROM.Machine n) (x : Word), ¬ Agrees q M x → 2 ≤ n) ∧
    (∀ x : Word, x ≠ [] → ¬ Agrees 0 (Blocks.twin scanner) x) ∧
    (∀ x : Word, ∃ j, RawTime.At (inputTree x) (word x) j ∧
      ∀ i, j≤i → CellStream.decode (bits (inputTree x) i) = some (zeros x.tail)) ∧
    (∀ x : Word, ∀ f : Word →. Word, ¬ JointGraph.Both (inputTree x) (Parity.encoded f x))

theorem domain (law : Simulation.Laws) : Domain := by
  intro n q M z
  let R := LogProof.Result (M false) (Contract.input q z)
  have b : JointGraph.Both (atInput q M z) R :=
    Result.tapeOfLaws law q M z (fun _ => Iff.rfl)
  have s : Numeric.sync (atInput q M z) R :=
    Coverage.onColumn law M q z (fun _ => Iff.rfl)
  exact ⟨CellLag.everywhere b s,CellStream.simultaneous b s⟩

theorem boundary (law : Simulation.Laws) : Domain ∧ Boundary :=
  ⟨domain law,@minimalOfLaws law,sharpOfLaws law,repairedOfLaws law,
    outsideOfLaws law⟩

end
#print axioms Fixed50.Offset.domain
#print axioms Fixed50.Offset.boundary
#print axioms Fixed50.Offset.oneBitOfLaws
#print axioms Fixed50.Offset.mismatchOfLaws
end Fixed50.Offset
