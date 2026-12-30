import Layout
namespace Grid
open Asm Reg PC
set_option maxHeartbeats 3000000
variable {n r c : Nat} (A : Plan n r c)
abbrev Holds (a : PC n r c) (s : Reg r c → Nat) := H (machine A) a s
def st (x z : Nat) (f : I r → Nat) (b : I c → Nat) : Reg r c → Nat
 | base i => if i=1 then x else if i=2 then z else 0
 | flag i => f i
 | bit j => b j
variable (j : I c) (f : I r → Nat) (b : I c → Nat) (x z : Nat)
theorem upX : inc (st x z f b) (mask 1) = st (x+1) z f b := by
 funext a; cases a <;> simp [inc,st,mask] <;> split <;> simp_all
theorem upZ : inc (st x z f b) (mask 2) = st x (z+1) f b := by
 funext a; cases a <;> simp [inc,st,mask] <;> split <;> simp_all <;> split <;> simp_all
theorem dnX : dec (st (x+1) z f b) (base 1) = st x z f b := by
 funext a; cases a <;> simp [dec,st] <;> split <;> simp_all
theorem dnZ : dec (st x (z+1) f b) (base 2) = st x z f b := by
 funext a; cases a <;> simp [dec,st] <;> split <;> simp_all <;> split <;> simp_all

theorem shift :
 Holds A (col j 5) (st x z f b) ↔ Holds A (col (nxt j) 0) (st (x+z) 0 f b) := by
 induction z generalizing x with
 | zero =>
   exact Asm.sub (P:=machine A) (a:=col j 5) (j:=base 2) (z:=col (nxt j) 0) (t:=col j 6) (valid r c) rfl _
 | succ z ih =>
   have h := Asm.sub (P:=machine A) (a:=col j 5) (j:=base 2) (z:=col (nxt j) 0) (t:=col j 6) (valid r c) rfl (st x (z+1) f b)
   have g := Asm.add (P:=machine A) (a:=col j 6) (m:=mask 1) (t:=col j 5) rfl (st x z f b)
   rw [ite_eq_right (by simp [st]),dnZ] at h
   rw [upX] at g
   rw [show x+z.succ=x+1+z by omega]
   exact h.trans (g.trans (ih _))

theorem double :
 Holds A (col j 2) (st x z f b) ↔ Holds A (col (nxt j) 0) (st (2*x+z) 0 f b) := by
 induction x generalizing z with
 | zero =>
   have h := Asm.sub (P:=machine A) (a:=col j 2) (j:=base 1) (z:=col j 5) (t:=col j 3) (valid r c) rfl (st 0 z f b)
   rw [ite_eq_left (by simp [st])] at h
   simpa using h.trans (shift A j f b 0 z)
 | succ x ih =>
   have h := Asm.sub (P:=machine A) (a:=col j 2) (j:=base 1) (z:=col j 5) (t:=col j 3) (valid r c) rfl (st (x+1) z f b)
   have g := Asm.add (P:=machine A) (a:=col j 3) (m:=mask 2) (t:=col j 4) rfl (st x z f b)
   have u := Asm.add (P:=machine A) (a:=col j 4) (m:=mask 2) (t:=col j 2) rfl (st x (z+1) f b)
   rw [ite_eq_right (by simp [st]),dnX] at h
   rw [upZ] at g u
   rw [show 2*x.succ+z=2*x+(z+1+1) by omega]
   exact h.trans (g.trans (u.trans (ih _)))
end Grid
