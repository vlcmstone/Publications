import Loops
namespace Grid
open Asm Reg PC
set_option maxHeartbeats 3000000
variable {n r c : Nat} (A : Plan n r c)
def clear (B : I c → Bool) (j : I c) (k : I c) : Nat :=
 if k.val<j.val then 0 else (B k).toNat
def pin (i k : I r) : Nat := if k=i then 1 else 0
def off (m : Nat) : I m → Nat := fun _ => 0
theorem one (j : I c) (f : I r → Nat) (B : I c → Bool) (x : Nat) (a : j.val<c) :
 Holds A (col j 0) (st x 0 f (clear B j)) ↔
 Holds A (col (nxt j) 0) (st (Block.digit x (B j)) 0 f (clear B (nxt j))) := by
 have h := Asm.sub (P:=machine A) (a:=col j 0) (j:=bit j) (z:=col j 2) (t:=col j 1) (valid r c)
   (by simp [machine,lower,a]) (st x 0 f (clear B j))
 have ne (k : I c) (b : k ≠ j) : clear B j k = clear B (nxt j) k := by
   have e : k.val < j.val ↔ k.val < (nxt j).val := by have d : (nxt j).val=j.val+1 := Nat.min_eq_right a; have u : k.val ≠ j.val := fun e => b (Fin.ext e); rw [d]; omega
   simp only [clear,e]
 cases e : B j with
 | false =>
   have g : clear B j = clear B (nxt j) := by
     funext k
     by_cases b : k=j
     · subst k; simp [clear,e]
     exact ne _ b
   rw [ite_eq_left (by simp [st,clear,e]),g] at h
   rw [g]; exact h.trans (double A j f _ x 0)
 | true =>
   have g : dec (st x 0 f (clear B j)) (bit j) = st x 0 f (clear B (nxt j)) := by
     funext k
     cases k with
     | bit k =>
       by_cases b : k=j
       · subst k; simp [dec,st,clear,nxt,e,show j.val < min c (j.val+1) by omega]
       simp [dec,st,b,ne _ b]
     | _ => simp [dec,st]
   rw [ite_eq_right (by simp [st,clear,e]),g] at h
   have u := Asm.add (P:=machine A) (a:=col j 1) (m:=mask 2) (t:=col j 2) rfl (st x 0 f (clear B (nxt j)))
   rw [upZ] at u
   exact h.trans (u.trans (double A j f _ x 1))

theorem cols (j : I c) (f : I r → Nat) (B : I c → Bool) (x : Nat)
 (w : List Bool) (len : j.val+w.length=c)
 (eq : ∀ k : I c, j.val ≤ k.val → B k = w[k.val-j.val]?.getD false) :
 Holds A (col j 0) (st x 0 f (clear B j)) ↔
 Holds A (ret (zero r)) (st (w.foldl Block.digit x) 0 f (off c)) := by
 induction w generalizing j x with
 | nil =>
   have b : clear B j = off c := by
     funext k
     unfold clear off
     split
     · rfl
     · rename_i h; rw [eq k (by omega)]; simp
   have e := Asm.add (P:=machine A) (a:=col j 0) (m:=fun _ => false) (t:=ret (zero r))
     (by simp [machine,lower,show ¬j.val<c by simp at len; omega]) (st x 0 f (off c))
   rw [b]; exact e
 | cons v w ih =>
   rw [List.length_cons] at len
   have a : j.val<c := by omega
   have e := eq j (by omega)
   simp at e
   rw [one A j f B x a,e,List.foldl_cons]
   have b : (nxt j).val=j.val+1 := by simp [nxt]; omega
   apply ih (nxt j) _ (by omega)
   intro k h
   rw [eq k (by omega),show k.val-j.val = (k.val-(nxt j).val)+1 by omega]
   simp
end Grid
