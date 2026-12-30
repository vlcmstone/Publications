import MinimalH
import ReadoutH
namespace SubmissionH
open Bare Bare.Tree LeftmostH
theorem allTime {a : Tree} {i : Nat} {b : Tree}
    (h : iter a i = some b) (d : D b = .yes) : orbit a i = some b :=
 ((transfer a i b).mpr ⟨h,d⟩).1
theorem noLater (r : List Tree) (i : Nat) (b : Tree)
    (h : orbit (Contract.chain OutputGuard.J r) (i+1) = some b) : D b ≠ .yes := by
 intro d
 obtain ⟨z,e,v⟩ := (OutputGuard.unique r).2 i
 have t := ((transfer _ _ _).mp ⟨h,d⟩).1
 rw [e] at t
 cases t
 rw [v] at d
 contradiction
theorem framed {n : Nat} (T : Tape.TM n) (p : Fin n) (x : List Bool) :
 let w := ReadoutH.frame x
 SizeH.nodes (Loader.E T p w) ≤ 100000 * (44*(n+(2*x.length+1)+1)+1)^3 ∧
 (Tape.stops T (Contract.input p w) ↔ ∃ i b, iter (Loader.E T p w) i = some b ∧ D b = .yes) := by
 have h := LeftmostH.U4 T p (ReadoutH.frame x)
 rw [ReadoutH.width] at h
 exact h
#print axioms noLater
#print axioms framed
#print axioms LeftmostH.U4
#print axioms SizeH.U4
#print axioms ReadoutH.decoded
#print axioms MinimalH.minimal
end SubmissionH
