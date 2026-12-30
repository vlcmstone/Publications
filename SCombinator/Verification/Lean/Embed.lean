import Rows
namespace Grid
open Reg PC Asm Stride
set_option maxHeartbeats 3000000
variable {n r c : Nat} (A : Plan n r c)
def copy (s : Store 3) : Reg r c → Nat
 | base i => s i
 | _ => 0
def lift (a : RM.Conf n 3) :=
 (idx (machine A).pc (old a.1),fill (machine A) (copy a.2))
theorem update (i : Fin 3) (s : Store 3) :
 Matrix.sub (fill (machine A) (copy s)) (idx (machine A).reg (base i)) =
 fill (machine A) (copy (RM.sub s i)) := by
 let l := (machine A).reg
 have h : l.xs.Nodup := valid r c
 funext j
 have eq : j = idx l (base i) ↔ l.xs.get j = base i := by
   constructor
   · intro e; rw [e,Asm.get]
   · intro e
     exact Fin.ext (List.Nodup.eq_of_getElem_eq h j.isLt (idx l (base i)).isLt (e.trans (Asm.get l _).symm))
 change (if j = idx l (base i) then copy s (l.xs.get j)-1 else copy s (l.xs.get j)) =
    copy (RM.sub s i) (l.xs.get j)
 simp only [eq]
 cases l.xs.get j <;> simp [copy,RM.sub]
theorem step (a : RM.Conf n 3) :
 Matrix.step (code (machine A)) (lift A a) = lift A (RM.step A.Q a) := by
 obtain ⟨j,s⟩ := a
 have u (i : Fin 3) :
    Matrix.add (fill (machine A) (copy s)) (fun k => mask i ((machine A).reg.xs.get k)) =
    fill (machine A) (copy (RM.add s i)) := by
   funext k
   simp only [Matrix.add,fill]
   suffices ∀ x : Reg r c, (if mask i x then copy s x + 1 else copy s x) = copy (RM.add s i) x from this _
   intro x; cases x <;> simp [copy,RM.add,mask]
 have e : (machine A).op (old j) = Grid.lower A (old j) := rfl
 simp only [Matrix.step,lift,code,Asm.get,e,Grid.lower,RM.step]
 cases A.Q j with
 | halt => rfl
 | inc => simp only [Asm.lower,u]
 | test i z t =>
   have b : fill (machine A) (copy s) (idx (machine A).reg (base i)) = s i := by
     simp only [fill,Asm.get,copy]
   simp only [Asm.lower,b,update]
   split <;> rfl
theorem oldH (a : RM.Conf n 3) :
 Matrix.Halts (code (machine A)) (lift A a) ↔ RM.Halts A.Q a := by
 have b (j) : Matrix.run (code (machine A)) (lift A a) j = lift A (RM.run A.Q a j) := by
   induction j with
   | zero => rfl
   | succ j ih => rw [Matrix.run,ih,step,RM.run]
 apply exists_congr
 intro j
 rw [b]
 generalize RM.run A.Q a j = v
 simp only [code,lift,Asm.get,show (machine A).op (old v.1) = Grid.lower A (old v.1) from rfl,Grid.lower]
 cases A.Q v.1 <;> simp [Asm.lower]
end Grid
