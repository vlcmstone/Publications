import VaultCost
namespace VaultSquare
open Grid GridMarks LogProof Bare SizeH
variable {n : Nat}
set_option maxHeartbeats 5000000
def width (n : Nat) (x : List Bool) := 88*(n+2)+18*Nat.sqrt (2*x.length)+38
theorem size (T : Tape.TM n) (p : Fin n) (x : List Bool) :
 (2*(Nat.sqrt (2*x.length)+2))^3 ≤ nodes (seed T p x) ∧
 nodes (seed T p x) ≤ 2196*(width n x)^3 + 36*width n x := by
 let w := ReadoutH.frame x
 let A := plan (finish T) (src p) w
 let L := labels A (marks (printer n))
 have v : w.tail.length = 2*x.length := by simp [w,ReadoutH.width]
 have z : Matrix.seed (P A) (initial A) = Grid.encode (finish T) (src p) w := by
   have b : blank (side w.tail) (side w.tail) 0 = (fun _ => 0) := by
     funext i; cases i <;> simp [blank,st,off]
   unfold initial
   change Matrix.seed (P A) (_,Asm.fill (machine A) (blank (side w.tail) (side w.tail) 0)) = _
   rw [b]; rfl
 have h := VaultCost.packed (P A) L (initial A)
 rw [z] at h
 have lo := Limits.floor (finish T) (src p) w
 have hi := Grid.bound (finish T) (src p) w
 rw [v] at lo hi
 have q := Asm.rows (machine A)
 change (Matrix.program (P A)).length ≤
   2*(pcs (Tape.size (n+2)) (side w.tail) (side w.tail)).xs.length at q
 conv at q => rhs; rw [Grid.count,SizeH.labels,side,v]
 change _ ≤ nodes (Matrix.protectedSeed (P A) L (initial A)) ∧
   nodes (Matrix.protectedSeed (P A) L (initial A)) ≤ _
 unfold width
 omega
theorem combined (T : Tape.TM n) (p : Fin n) (x y : List Bool) :
 let a := seed T p x
 let R := Result T (Contract.input p (ReadoutH.frame x)) y
 ((2*(Nat.sqrt (2*x.length)+2))^3 ≤ nodes a ∧ nodes a ≤ 2196*(width n x)^3 + 36*width n x) ∧
 (R ↔ Vault.Answer orbit a y) ∧ (R ↔ Vault.Answer LeftmostH.iter a y) ∧
 (R ↔ Vault.Any a y) ∧
 (R → ∀ t, Free.Path a t → D t = .yes → Vault.read t = y) ∧
 (∃ t, Free.Miss a t ∧ ∀ z, Free.Path t z → D z ≠ .yes) := by
 obtain ⟨f,g,h⟩ := all T p x y
 refine ⟨size T p x,f,g,h,fun u t e d => Vault.uniqueResult (every T p x t e d) u,?_⟩
 unfold seed Matrix.protectedSeed Vault.packedSeed
 exact Vault.blocked _ _ _
#print axioms combined
#check combined
end VaultSquare
