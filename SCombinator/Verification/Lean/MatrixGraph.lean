import VaultSafety
import LoadTime
namespace Matrix
open Stride LogProof
variable {n k : Nat} (P : Program n k) (lab : Labels (n+n))
def signal (a : Conf n k) : List Bool :=
 match P a.1 with
 | .halt => []
 | .inc _ _ => (lab (F a.1)).toList
 | .test j _ _ => if a.2 j=0 then (lab (Z a.1)).toList else (lab (F a.1)).toList

theorem emits (a : Conf n k) (l : List (Fin n)) (b : a.1 ∈ l) (g : P a.1 ≠ .halt) :
 pulse lab (Matrix.view P a) (l.flatMap (Matrix.row P)) = signal P lab a := by
 induction l with
 | nil => simp at b
 | cons j l ih =>
   rw [List.flatMap_cons]
   by_cases e : j = a.1
   · subst j
     unfold Matrix.row signal
     cases h : P a.1 with
     | halt => contradiction
     | inc => simp [pulse,fval,flag]
     | test i z t => simp [pulse,fval,zval P a _ _ _ _ h,flag]
   · have u := ih ((List.mem_cons.mp b).resolve_left (Ne.symm e))
     unfold Matrix.row
     cases h : P j with
     | halt => exact u
     | inc => simp [pulse,fval,flag,e]; exact u
     | test i z t => simp [pulse,fval,zval P a _ _ _ _ h,flag,e]; exact u

def emitted (a : Conf n k) : Nat → List Bool
 | 0 => []
 | i+1 => emitted a i ++ signal P lab (Matrix.run P a i)
def Graph (a : Conf n k) (w : List Bool) :=
 ∃ i, First (fun j => P (Matrix.run P a j).1 = .halt) i ∧ emitted P lab a i = w

theorem historyEq (a : Conf n k) (i : Nat) (b : ∀ j, j<i → P (Matrix.run P a j).1 ≠ .halt) :
 history lab (program P) (fun j => Matrix.view P (Matrix.run P a j)) i = emitted P lab a i := by
 induction i with
 | zero => rfl
 | succ i ih =>
   rw [history,emitted,ih (fun j h => b j (by omega))]
   exact congrArg _ (emits P lab _ (List.finRange n) (by simp) (b i (by omega)))


theorem tickRM (P : Program n k) (a : Conf n k) (i : Nat) :
 Matrix.run P a (i+1) = Matrix.run P (step P a) i := by
 induction i with
 | zero => rfl
 | succ i ih => exact congrArg (step P) ih
theorem prefixRM (P : Program n k) (lab : Labels (n+n)) (a : Conf n k) (i : Nat) :
 emitted P lab a (i+1) = signal P lab a ++ emitted P lab (step P a) i := by
 induction i with
 | zero => simp [emitted,Matrix.run]
 | succ i ih => rw [emitted,ih,tickRM,List.append_assoc]; rfl


theorem silent (a : Conf n k) (w : List Bool) (g : P a.1 ≠ .halt)
 (b : signal P lab a = []) :
 Graph P lab a w ↔ Graph P lab (step P a) w := by
 constructor
 · rintro ⟨_|i,⟨h,f⟩,e⟩
   · exact (g h).elim
   rw [prefixRM,b,List.nil_append] at e
   exact ⟨i,⟨by rw [tickRM] at h; exact h,fun j l => by dsimp only; rw [← tickRM]; exact f (j+1) (by omega)⟩,e⟩
 · rintro ⟨i,⟨h,f⟩,e⟩
   refine ⟨i+1,⟨by dsimp only; rw [tickRM]; exact h,?_⟩,by rw [prefixRM,b,e,List.nil_append]⟩
   intro j u
   cases j with
   | zero => exact g
   | succ j => dsimp only; rw [tickRM]; exact f _ (by omega)
def protectedSeed (a : Conf n k) := Vault.packedSeed lab (program P) (view P a)
theorem protectedGraph (a : Conf n k) (w : List Bool) :
 let u := protectedSeed P lab a
 (Graph P lab a w ↔ Vault.Answer Bare.orbit u w) ∧ (Graph P lab a w ↔ Vault.Any u w) := by
 have b : Graph P lab a w ↔ LogProof.Answer LeftmostH.iter (LogProof.compiled lab (program P) (RM.startLog (view P a))) w := by
   symm
   unfold Graph
   refine (LogProof.exactTable lab (RM.ready _) (legal P a) w).trans ?_
   apply exists_congr
   intro i
   simp only [First,terminal]
   exact and_congr_right fun v => by rw [Matrix.historyEq P lab a i v.2]
 have u := b.trans (Unified.correct lab (legal P a) w).1
 obtain ⟨f,g⟩ := Vault.relate lab (legal P a) w
 exact ⟨⟨fun h => f (u.mp h),fun h => u.mpr (g (Vault.lift h))⟩,
   ⟨fun h => Vault.lift (f (u.mp h)),fun h => u.mpr (g h)⟩⟩
end Matrix
