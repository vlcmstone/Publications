import SubmissionH
namespace SharpH
open Stride Head45 Head45.Term Return47 Routes60 Dir Bank49 Indexed Grove SizeH
variable {n k : Nat}
set_option maxHeartbeats 1500000
theorem tight (P : RM.Program n k) (q : Fin n) (x : Store k) (h : ∀ i, x i=0) :
 nodes (Bare.E P (q,x)) ≤ 17568 * (n+1)^3 := by
 have f : ∀ i, RM.view P (q,x) i ≤ 1 := by
   intro i
   simp only [RM.view,RM.flag]
   cases RM.watch P i <;> simp [h] <;> split <;> omega
 have g := memBound _ f
 have e := ctrlBound P (List.finRange n)
 rw [List.length_finRange] at e
 have m := rawBound (RM.program P) (RM.startLog (RM.view P (q,x)))
 have u := total (Stride.raw (RM.program P) (RM.startLog (RM.view P (q,x))))
 change nodes (Bare.strip (Seal145.close (Stride.raw (RM.program P) (RM.startLog (RM.view P (q,x)))))) ≤ _
 have c : 2*(27+2*(4+n*(2*rowBound (n+n)))+
    ((282+42*M (n+n))*((n+n+1)*(1+M (n+n)))+18*(M (n+n)+2))) ≤ 17568*(n+1)^3 := by
   unfold rowBound M
   grind
 unfold RM.program at *
 omega
theorem compact (T : Tape.TM n) (p : Fin n) (x : List Bool) :
 nodes (Loader.E T p x) ≤ 17568 * (44*(n+x.length+1)+1)^3 := by
 have b : ∀ i, (Tape.boundary (Loader.blank n x)).2 i = 0 := by
   intro i; simp [Tape.boundary,Loader.blank,Tape.reg,Tape.number]
 have g := tight (Tape.prog (Loader.extend T p x))
    (Tape.boundary (Loader.blank n x)).1 (Tape.boundary (Loader.blank n x)).2 b
 change _ ≤ 17568 * (44*Loader.count n x+1)^3
 rw [← labels (Loader.count n x)]
 exact g

theorem both (T : Tape.TM n) (p : Fin n) (x : List Bool) :
 nodes (Loader.E T p x) ≤ 17568 * (44*(n+x.length+1)+1)^3 ∧
 (Tape.stops T (Contract.input p x) ↔
 ∃ k y, Bare.orbit (Loader.E T p x) k = some y ∧ Bare.D y = .yes) ∧
 (Tape.stops T (Contract.input p x) ↔
 ∃ k y, LeftmostH.iter (Loader.E T p x) k = some y ∧ Bare.D y = .yes) := by
 have a := Loader.U4 T p x
 simp only [← Contract.yes] at a
 exact ⟨compact T p x,a,(LeftmostH.U4 T p x).2⟩
#print axioms both
#check both
end SharpH
