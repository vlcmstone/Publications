import Columns
namespace Grid
open Reg PC Asm
set_option maxHeartbeats 3000000
variable {n r c : Nat} (A : Plan n r c)
def blank (r c x : Nat) := st x 0 (off r) (off c)

theorem back (i j : I r) (x : Nat) (le : j.val ≤ i.val) :
 Holds A (ret j) (st x 0 (pin i) (off c)) ↔ Holds A (row (nxt i)) (blank r c x) := by
 have b := Asm.sub (P:=machine A) (a:=ret j) (j:=flag j) (z:=ret (nxt j)) (t:=row (nxt j))
   (valid r c) rfl (st x 0 (pin i) (off c))
 by_cases h : j=i
 · subst j
   have e : dec (st x 0 (pin i) (off c)) (flag i) = blank r c x := by
     funext a
     cases a with
     | flag k => by_cases g : k=i <;> simp [dec,blank,st,off,pin,g]
     | _ => simp [dec,blank,st]
   rw [ite_eq_right (by simp [st,pin]),e] at b
   exact b
 have l : j.val ≠ i.val := fun e => h (Fin.ext e)
 have ne : (nxt j).val=j.val+1 := Nat.min_eq_right (by omega)
 rw [ite_eq_left (by simp [st,pin,h])] at b
 exact b.trans (back i (nxt j) x (by omega))
termination_by i.val-j.val
decreasing_by omega

theorem block (i : I r) (x : Nat) (w : List Bool) (len : w.length=c) (a : i.val<r)
 (e : ∀ k : I c, A.bits i k = w[k.val]?.getD false) :
 Holds A (row i) (blank r c x) ↔ Holds A (row (nxt i)) (blank r c (w.foldl Block.digit x)) := by
 have b := Asm.add (P:=machine A) (a:=row i) (m:=load (A.bits i) i) (t:=col (zero c) 0)
    (by simp [machine,lower,a]) (blank r c x)
 have g : inc (blank r c x) (load (A.bits i) i) = st x 0 (pin i) (clear (A.bits i) (zero c)) := by
   funext t
   cases t with
   | base => rfl
   | bit j => cases eq : A.bits i j <;> simp [inc,blank,st,off,load,clear,zero,eq]
   | flag j => simp [inc,blank,st,off,load,pin]
 rw [g] at b
 have h := cols A (zero c) (pin i) (A.bits i) x w (by simp [zero,len]) (by intro k _; simpa [zero] using e k)
 exact b.trans (h.trans (back A i (zero r) _ (by simp [zero])))

theorem loop (i : I r) (x : Nat) (l : List (List Bool)) (len : i.val+l.length=r)
 (width : ∀ w ∈ l, w.length = c)
 (e : ∀ j : I r, i.val ≤ j.val → ∀ k : I c,
   A.bits j k = (l[j.val-i.val]?.getD [])[k.val]?.getD false) :
 Holds A (row i) (blank r c x) ↔
 Holds A (old A.start) (blank r c (l.flatten.foldl Block.digit x)) := by
 induction l generalizing i x with
 | nil =>
   have b := Asm.add (P:=machine A) (a:=row i) (m:=fun _ => false) (t:=old A.start)
      (by simp [machine,lower,show ¬i.val<r by simp at len; omega]) (blank r c x)
   exact b
 | cons w l ih =>
   rw [List.length_cons] at len
   have a : i.val<r := by omega
   have t := block A i x w (width w (by simp)) a (by intro k; simpa using e i (by omega) k)
   rw [List.flatten_cons,List.foldl_append]
   apply t.trans
   have u : (nxt i).val=i.val+1 := Nat.min_eq_right a
   apply ih (nxt i) _ (by omega) (fun v h => width v (by simp [h]))
   intro j h k
   rw [e j (by omega),show j.val-i.val=j.val-(nxt i).val+1 by omega]
   simp
end Grid
