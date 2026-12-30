import Price
namespace Clock
open Asm Grid Grid.Reg Grid.PC
set_option maxHeartbeats 3000000
variable {n r c : Nat} (A : Plan n r c)
def overhead (i : Nat) : Nat → Nat
 | 0 => 1
 | k+1 => i+3+overhead (i+1) k
theorem cat (x : Nat) (w v : List Bool) :
 price x (w++v) = price x w + price (w.foldl Block.digit x) v := by
 induction w generalizing x <;> simp [price, *,Nat.add_assoc]
theorem back (i j : I r) (x : Nat) (le : j.val ≤ i.val) :
 Trip (machine A) (ret j) (st x 0 (pin i) (off c)) (row (nxt i)) (blank r c x) (i.val-j.val+1) := by
 have b := Clock.sub (P:=machine A) (a:=ret j) (j:=flag j) (z:=ret (nxt j)) (t:=row (nxt j))
   (valid r c) rfl (st x 0 (pin i) (off c))
 by_cases h : j=i
 · subst j
   have e : dec (st x 0 (pin i) (off c)) (flag i) = blank r c x := by
     funext a
     cases a with
     | flag k => by_cases g : k=i <;> simp [dec,blank,st,off,pin,g]
     | _ => simp [dec,blank,st]
   rw [ite_eq_right (by simp [st,pin]),e] at b
   simpa using b
 have l : j.val ≠ i.val := fun e => h (Fin.ext e)
 have ne : (nxt j).val=j.val+1 := Nat.min_eq_right (by omega)
 rw [ite_eq_left (by simp [st,pin,h])] at b
 exact (b.trans (back i (nxt j) x (by omega))).time (by omega)
termination_by i.val-j.val
decreasing_by omega

theorem block (i : I r) (x : Nat) (w : List Bool) (len : w.length=c) (a : i.val<r)
 (e : ∀ k : I c, A.bits i k = w[k.val]?.getD false) :
 Trip (machine A) (row i) (blank r c x) (row (nxt i)) (blank r c (w.foldl Block.digit x)) (price x w+i.val+3) := by
 have b := Clock.add (P:=machine A) (a:=row i) (m:=load (A.bits i) i) (t:=col (zero c) 0)
    (by simp [machine,Grid.lower,a]) (blank r c x)
 have g : inc (blank r c x) (load (A.bits i) i) = st x 0 (pin i) (clear (A.bits i) (zero c)) := by
   funext t
   cases t with
   | base => rfl
   | bit j => cases eq : A.bits i j <;> simp [inc,blank,st,off,load,clear,zero,eq]
   | flag j => simp [inc,blank,st,off,load,pin]
 rw [g] at b
 have h := cols A (zero c) (pin i) (A.bits i) x w (by simp [zero,len]) (by intro k _; simpa [zero] using e k)
 exact (b.trans (h.trans (back A i (zero r) _ (by simp [zero])))).time (by simp [zero]; omega)

theorem loop (i : I r) (x : Nat) (l : List (List Bool)) (len : i.val+l.length=r)
 (width : ∀ w ∈ l, w.length = c)
 (e : ∀ j : I r, i.val ≤ j.val → ∀ k : I c,
   A.bits j k = (l[j.val-i.val]?.getD [])[k.val]?.getD false) :
 Trip (machine A) (row i) (blank r c x)
  (old A.start) (blank r c (l.flatten.foldl Block.digit x)) (price x l.flatten + overhead i.val l.length) := by
 induction l generalizing i x with
 | nil =>
   have b := Clock.add (P:=machine A) (a:=row i) (m:=fun _ => false) (t:=old A.start)
      (by simp [machine,Grid.lower,show ¬i.val<r by simp at len; omega]) (blank r c x)
   exact b
 | cons w l ih =>
   rw [List.length_cons] at len
   have a : i.val<r := by omega
   have t := block A i x w (width w (by simp)) a (by intro k; simpa using e i (by omega) k)
   rw [List.flatten_cons,List.foldl_append,cat,List.length_cons,overhead]
   have u : (nxt i).val=i.val+1 := Nat.min_eq_right a
   have q := ih (nxt i) (w.foldl Block.digit x) (by omega) (fun v h => width v (by simp [h]))
   rw [u] at q
   suffices e : ∀ j : I r, (nxt i).val ≤ j.val → ∀ k : I c,
     A.bits j k = (l[j.val-(nxt i).val]?.getD [])[k.val]?.getD false by
     rw [u] at e
     exact (t.trans (q e)).time (by omega)
   intro j h k
   rw [e j (by omega),show j.val-i.val=j.val-(nxt i).val+1 by omega]
   simp

theorem overheadEq (i k : Nat) :
 2*overhead i k = 2*i*k+k*k+5*k+2 := by
 induction k generalizing i with
 | zero => simp [overhead]
 | succ k ih =>
   have h := ih (i+1)
   simp only [overhead,Nat.mul_succ,Nat.succ_mul,Nat.mul_add,Nat.add_mul] at h ⊢
   omega
theorem elapsed (T : Tape.TM n) (p : Fin n) (x : List Bool) :
 let B := x.tail
 let d := side B
 let G := plan T p x
 ∃ t, Trip (machine G) (row (zero d)) (blank d d 0)
     (old G.start) (blank d d (Tape.number B)) t ∧
     2*t+8*(B.map Bool.toNat).sum = 14*Tape.number B + 7*(d*d)+5*d+2 := by
 dsimp only
 let d := side x.tail
 let l := square x.tail
 have u : x.tail.length < d*d := Nat.lt_succ_sqrt _
 obtain ⟨a,b,g⟩ := tile d d (List.replicate (d*d-x.tail.length) false ++ x.tail.reverse)
    (by rw [List.length_append,List.length_replicate,List.length_reverse]; omega)
 change l.length = d at a
 change l.flatten = _ at b
 have z := loop (plan T p x) (zero d) 0 l (by simp [zero,a,d]) g (by
   intro j _ k; simp [plan,grid,zero,l])
 have e := Block.loads l x.tail _ b
 rw [Block.sequential] at e
 rw [e,a] at z
 refine ⟨_,z,?_⟩
 have s := sum 0 l.flatten
 rw [e,b,List.length_append,List.length_replicate,List.length_reverse] at s
 have f (i : Nat) : ((List.replicate i false).map Bool.toNat).sum = 0 := by
   induction i <;> simp [List.replicate_succ, *]
 rw [List.map_append,List.sum_append,f,List.map_reverse,List.sum_reverse] at s
 have h := overheadEq 0 d
 rw [b]
 change 2*(price 0 _ + overhead 0 d) + _ = 14*_ + 7*(d*d)+5*d+2
 simp only [Nat.mul_zero,Nat.zero_mul] at h
 omega
#print axioms elapsed
end Clock
