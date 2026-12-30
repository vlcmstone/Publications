import Clock
namespace Clock
open Asm Grid Grid.Reg Grid.PC
set_option maxHeartbeats 3000000
variable {n r c : Nat} (A : Plan n r c)
def price (x : Nat) : List Bool → Nat
 | [] => 0
 | b::w => (7*x+3*b.toNat+3) + price (Block.digit x b) w
theorem one (j : I c) (f : I r → Nat) (B : I c → Bool) (x : Nat) (a : j.val<c) :
 Trip (machine A) (col j 0) (st x 0 f (clear B j))
  (col (nxt j) 0) (st (Block.digit x (B j)) 0 f (clear B (nxt j))) (7*x+3*(B j).toNat+3) := by
 have h := Clock.sub (P:=machine A) (a:=col j 0) (j:=bit j) (z:=col j 2) (t:=col j 1) (valid r c)
   (by simp [machine,Grid.lower,a]) (st x 0 f (clear B j))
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
   rw [g]; exact (h.trans (double A j f _ x 0)).time (by simp;omega)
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
   have u := Clock.add (P:=machine A) (a:=col j 1) (m:=mask 2) (t:=col j 2) rfl (st x 0 f (clear B (nxt j)))
   rw [upZ] at u
   exact (h.trans (u.trans (double A j f _ x 1))).time (by simp;omega)

theorem cols (j : I c) (f : I r → Nat) (B : I c → Bool) (x : Nat)
 (w : List Bool) (len : j.val+w.length=c)
 (eq : ∀ k : I c, j.val ≤ k.val → B k = w[k.val-j.val]?.getD false) :
 Trip (machine A) (col j 0) (st x 0 f (clear B j))
  (ret (zero r)) (st (w.foldl Block.digit x) 0 f (off c)) (price x w+1) := by
 induction w generalizing j x with
 | nil =>
   have b : clear B j = off c := by
     funext k
     unfold clear off
     split
     · rfl
     · rename_i h; rw [eq k (by omega)]; simp
   have e := Clock.add (P:=machine A) (a:=col j 0) (m:=fun _ => false) (t:=ret (zero r))
     (by simp [machine,Grid.lower,show ¬j.val<c by simp at len; omega]) (st x 0 f (off c))
   rw [b]; exact e
 | cons v w ih =>
   rw [List.length_cons] at len
   have a : j.val<c := by omega
   have e := eq j (by omega)
   simp at e
   have h := one A j f B x a
   rw [e] at h
   rw [List.foldl_cons,price,Nat.add_assoc]
   apply h.trans
   have b : (nxt j).val=j.val+1 := by simp [nxt]; omega
   apply ih (nxt j) _ (by omega)
   intro k h
   rw [eq k (by omega),show k.val-j.val = (k.val-(nxt j).val)+1 by omega]
   simp

theorem sum (x : Nat) (w : List Bool) :
 price x w + 7*x + 4*(w.map Bool.toNat).sum = 7*w.foldl Block.digit x + 3*w.length := by
 induction w generalizing x with
 | nil => simp [price]
 | cons b w ih =>
   have h := ih (Block.digit x b)
   simp only [price,List.foldl_cons,List.map_cons,List.sum_cons,List.length_cons]
   unfold Block.digit at *
   omega
end Clock
