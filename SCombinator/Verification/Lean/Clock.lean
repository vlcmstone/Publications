import Lower
namespace Clock
open Asm Grid Grid.Reg Grid.PC
set_option maxHeartbeats 3000000
variable {α β : Type} [DecidableEq α] [DecidableEq β] (P : Code α β)
def Trip (a : α) (s : β → Nat) (b : α) (v : β → Nat) (i : Nat) :=
 Matrix.run (code P) (idx P.pc a, fill P s) i = (idx P.pc b, fill P v)
variable {P} {a b d : α} {s v w : β → Nat} {i j : Nat}
theorem Trip.time (h : Trip P a s b v i) {t} (e : i=t) : Trip P a s b v t := e ▸ h
theorem Trip.trans (h : Trip P a s b v i) (g : Trip P b v d w j) : Trip P a s d w (i+j) := by
 have l (k) : Matrix.run (code P) (idx P.pc a, fill P s) (i+k) =
    Matrix.run (code P) (idx P.pc b, fill P v) k := by
   induction k with
   | zero => exact h
   | succ k ih => exact congrArg (Matrix.step (code P)) ih
 exact (l j).trans g
variable {t z : α} {m : β → Bool} {j : β}
theorem add (e : P.op a = .add m t) (s : β → Nat) :
 Trip P a s t (inc s m) 1 := by

 simp only [Trip,Matrix.run,Matrix.step,code,Asm.get,e,Asm.lower]; rfl

theorem sub (b : Valid P.reg) (e : P.op a = .sub j z t) (s : β → Nat) :
 if s j=0 then Trip P a s z s 1 else Trip P a s t (dec s j) 1 := by
 have eq : Matrix.sub (fill P s) (idx P.reg j) = fill P (dec s j) := by
   funext i
   have x : P.reg.xs.get i = j ↔ i = idx P.reg j := by
     constructor
     · intro h
       exact Fin.ext (List.Nodup.eq_of_getElem_eq b i.isLt (idx P.reg j).isLt (h.trans (Asm.get P.reg j).symm))
     · intro h; rw [h,Asm.get]
   simp only [Matrix.sub,fill,dec,x]

 simp only [Trip,Matrix.run,Matrix.step,code,Asm.get,e,Asm.lower,eq]
 have g : fill P s (idx P.reg j) = s j := by simp only [fill,Asm.get]
 rw [g]
 split <;> rfl

variable {n r c : Nat} (A : Plan n r c)
variable (j : I c) (f : I r → Nat) (b : I c → Nat) (x z : Nat)
theorem shift :
 Trip (machine A) (col j 5) (st x z f b) (col (nxt j) 0) (st (x+z) 0 f b) (2*z+1) := by
 induction z generalizing x with
 | zero =>
   have h := Clock.sub (P:=machine A) (a:=col j 5) (j:=base 2) (z:=col (nxt j) 0) (t:=col j 6) (valid r c) rfl (st x 0 f b)
   rw [ite_eq_left (by simp [st])] at h
   exact h
 | succ z ih =>
   have h := Clock.sub (P:=machine A) (a:=col j 5) (j:=base 2) (z:=col (nxt j) 0) (t:=col j 6) (valid r c) rfl (st x (z+1) f b)
   have g := Clock.add (P:=machine A) (a:=col j 6) (m:=mask 1) (t:=col j 5) rfl (st x z f b)
   rw [ite_eq_right (by simp [st]),dnZ] at h
   rw [upX] at g
   rw [show x+z.succ=x+1+z by omega]
   exact (h.trans (g.trans (ih _))).time (by omega)

theorem double :
 Trip (machine A) (col j 2) (st x z f b) (col (nxt j) 0) (st (2*x+z) 0 f b) (7*x+2*z+2) := by
 induction x generalizing z with
 | zero =>
   have h := Clock.sub (P:=machine A) (a:=col j 2) (j:=base 1) (z:=col j 5) (t:=col j 3) (valid r c) rfl (st 0 z f b)
   rw [ite_eq_left (by simp [st])] at h
   simpa using (h.trans (shift A j f b 0 z)).time (t:=7*0+2*z+2) (by omega)
 | succ x ih =>
   have h := Clock.sub (P:=machine A) (a:=col j 2) (j:=base 1) (z:=col j 5) (t:=col j 3) (valid r c) rfl (st (x+1) z f b)
   have g := Clock.add (P:=machine A) (a:=col j 3) (m:=mask 2) (t:=col j 4) rfl (st x z f b)
   have u := Clock.add (P:=machine A) (a:=col j 4) (m:=mask 2) (t:=col j 2) rfl (st x (z+1) f b)
   rw [ite_eq_right (by simp [st]),dnX] at h
   rw [upZ] at g u
   rw [show 2*x.succ+z=2*x+(z+1+1) by omega]
   exact (h.trans (g.trans (u.trans (ih _)))).time (by omega)

end Clock
