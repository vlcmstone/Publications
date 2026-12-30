import GridMarks
namespace VaultSquare
open Grid Grid.PC GridMarks Asm LogProof Stride Bare
set_option maxHeartbeats 5000000
variable {n r c : Nat}
def initial (A : Plan n r c) : Matrix.Conf (N A) (K A) :=
 (idx (machine A).pc (row (zero r)),fill (machine A) (blank r c 0))
theorem base (T : Tape.TM n) (p : Fin n) (x y : List Bool) (out : Print n) :
 let A := plan T p x
 Out A (marks out) (initial A) y ↔ Produces T out (Contract.input p x) y := by
 let A := plan T p x
 let d := side x.tail
 let l := square x.tail
 have u : x.tail.length < d*d := Nat.lt_succ_sqrt _
 obtain ⟨a,b,g⟩ := tile d d (List.replicate (d*d-x.tail.length) false ++ x.tail.reverse)
    (by rw [List.length_append,List.length_replicate,List.length_reverse]; omega)
 change l.length = d at a
 change l.flatten = _ at b
 have z := Clock.loop (quiet A) (zero d) 0 l (by simp [zero,a,d]) g (by
   intro j _ k; simp [quiet,A,plan,grid,zero,l])
 have e := Block.loads l x.tail _ b
 rw [Block.sequential] at e
 rw [e,a] at z

 let v := Tape.boundary (Contract.input p x)
 have m : blank d d (Tape.number x.tail) = copy (r:=d) (c:=d) v.2 := by
   funext i
   cases i with
   | base j => rcases Tape.cases3 j with h|h|h <;> subst j <;> rfl
   | _ => rfl
 rw [m] at z
 have q := unwind A (marks out) (initial A) (Clock.price 0 l.flatten + Clock.overhead 0 d) y
 have k : Matrix.run (P (quiet A)) (initial A) (Clock.price 0 l.flatten + Clock.overhead 0 d) = Grid.lift A v := z
 erw [k] at q
 exact q.trans ((oldGraph A _ v y (markZ out)).trans tape)
def seed (T : Tape.TM n) (q : Fin n) (x : List Bool) :=
 let A := plan (finish T) (src q) (ReadoutH.frame x)
 Matrix.protectedSeed (P A) (labels A (marks (printer n))) (initial A)
theorem all (T : Tape.TM n) (q : Fin n) (x y : List Bool) :
 let a := seed T q x
 let R := Result T (Contract.input q (ReadoutH.frame x)) y
 (R ↔ Vault.Answer orbit a y) ∧ (R ↔ Vault.Answer LeftmostH.iter a y) ∧
 (R ↔ Vault.Any a y) := by
 let w := ReadoutH.frame x
 let A := plan (finish T) (src q) w
 have e := (scanned T (Contract.input q w) (w:=y)).symm.trans
   (base (finish T) (src q) w y (printer n)).symm
 obtain ⟨h,g⟩ := Matrix.protectedGraph (P A) (labels A (marks (printer n))) (initial A) y
 exact ⟨e.trans h,(e.trans h).trans (Vault.lo _ _),e.trans g⟩
theorem every (T : Tape.TM n) (q : Fin n) (x : List Bool) (t : Tree)
 (p : Free.Path (seed T q x) t) (v : D t = .yes) :
 Result T (Contract.input q (ReadoutH.frame x)) (Vault.read t) :=
 (all T q x _).2.2.mpr ⟨_,p,v,rfl⟩
#print axioms all
#print axioms every
end VaultSquare
