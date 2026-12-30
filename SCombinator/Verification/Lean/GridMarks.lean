import MatrixGraph
namespace GridMarks
open Grid Grid.PC Asm LogProof Stride
set_option maxHeartbeats 3000000
variable {n r c : Nat} (A : Plan n r c) (lab : Labels (n+n))
abbrev N (A : Plan n r c) := (machine A).pc.xs.length
abbrev K (A : Plan n r c) := (machine A).reg.xs.length
def decorate (i : Fin (N A)) : Option Bool :=
 match (machine A).pc.xs.get i with
 | old j => lab (RM.F j)
 | _ => none
def labels : Labels (N A+N A) := decorate A lab ∘ Matrix.label
def quiet (A : Plan n r c) : Plan n r c := {A with Q := fun _ => .halt}
abbrev P := code (machine A)
def Out (v : Matrix.Conf (N A) (K A)) (w : List Bool) :=
 Matrix.Graph (P A) (labels A lab) v w
theorem unwind (v : Matrix.Conf (N A) (K A)) (i : Nat) (w : List Bool) :
 Out A lab v w ↔ Out A lab (Matrix.run (P (quiet A)) v i) w := by
 induction i generalizing v with
 | zero => rfl
 | succ i ih =>
   erw [Matrix.tickRM (P (quiet A)) v i]
   apply Iff.trans _ (ih _)
   by_cases h : P (quiet A) v.1 = .halt
   · erw [Matrix.step,h]
   have b : P (quiet A) v.1 = P A v.1 ∧ decorate A lab v.1 = none := by
     change Asm.lower (machine A) (Grid.lower (quiet A) ((machine A).pc.xs.get v.1)) ≠ .halt at h
     change Asm.lower (machine A) (Grid.lower (quiet A) ((machine A).pc.xs.get v.1)) =
       Asm.lower (machine A) (Grid.lower A ((machine A).pc.xs.get v.1)) ∧ _
     unfold decorate
     cases e : (machine A).pc.xs.get v.1 with
     | old j => rw [e] at h; exact (h rfl).elim
     | row j => exact ⟨rfl,rfl⟩
     | ret j => exact ⟨rfl,rfl⟩
     | col j f => exact ⟨rfl,rfl⟩
   have e : Matrix.step (P (quiet A)) v = Matrix.step (P A) v := by erw [Matrix.step,b.1,Matrix.step]; rfl
   rw [e]
   apply Matrix.silent _ _ _ _ (b.1 ▸ h)
   have f : labels A lab (Matrix.F v.1) = none := by
     simp [labels,Matrix.label,Matrix.F,b.2]
   have z : labels A lab (Matrix.Z v.1) = none := by
     simp [labels,Matrix.label,Matrix.Z,show ¬N A + v.1.val < N A by omega,b.2]
   unfold Matrix.signal
   split <;> simp [f,z]
theorem emittedOld (u : RM.Conf n 3) (same : ∀ j, lab (RM.Z j) = lab (RM.F j)) :
 Matrix.signal (P A) (labels A lab) (Grid.lift A u) = signal A.Q lab u := by
 have b : P A (Grid.lift A u).1 = Asm.lower (machine A) (Grid.lower A (old u.1)) := by
   simp only [P,Asm.code,Grid.lift,Asm.get]; rfl
 have f : labels A lab (Matrix.F (Grid.lift A u).1) = lab (RM.F u.1) := by
   have e (i : Fin (N A)) : Matrix.label (Matrix.F i) = i := by simp [Matrix.label,Matrix.F]
   rw [labels,Function.comp_apply,e]
   simp only [decorate,Grid.lift,Asm.get]
 have z : labels A lab (Matrix.Z (Grid.lift A u).1) = lab (RM.F u.1) := by
   have e (i : Fin (N A)) : Matrix.label (Matrix.Z i) = i := by
     simp [Matrix.label,Matrix.Z,show ¬N A + i.val < N A by omega]
   rw [labels,Function.comp_apply,e]
   simp only [decorate,Grid.lift,Asm.get]
 rw [Matrix.signal,b,signal]
 simp only [Grid.lower]
 cases A.Q u.1 <;> simp [Asm.lower,f,z,same]
theorem oldGraph (u : RM.Conf n 3) (w : List Bool) (same : ∀ j, lab (RM.Z j) = lab (RM.F j)) :
 Out A lab (Grid.lift A u) w ↔ Graph A.Q lab u w := by
 have b (j) : Matrix.run (P A) (Grid.lift A u) j = Grid.lift A (RM.run A.Q u j) := by
   induction j with
   | zero => rfl
   | succ j ih => rw [Matrix.run,ih,Grid.step,RM.run]
 have e (i) : Matrix.emitted (P A) (labels A lab) (Grid.lift A u) i = emitted A.Q lab u i := by
   induction i with
   | zero => rfl
   | succ i ih => rw [Matrix.emitted,emitted,ih,b,emittedOld A lab _ same]
 have g (v : RM.Conf n 3) : P A (Grid.lift A v).1 = .halt ↔ A.Q v.1 = .halt := by
   simp only [P,Asm.code,Grid.lift,Asm.get,show (machine A).op (old v.1) = Grid.lower A (old v.1) from rfl,Grid.lower]
   cases A.Q v.1 <;> simp [Asm.lower]
 unfold Out Matrix.Graph Graph
 simp only [First,b,e,g]
end GridMarks
