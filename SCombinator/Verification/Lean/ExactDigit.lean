import LocalBlocks
namespace ExactDigit
open SizeH Head45 Head45.Term Routes60 Dir Indexed Grove Stride
theorem exactTile (m : Nat) (v : Digit) :
 cost (tile m v) = 186+42*m+48*v.val := by
 simp [tile,cost,Pn,wire,mid,X,U,give]
 omega
theorem exactStream (m : Nat) (v : List Digit) :
 cost (stream m v) = (186+42*m)*v.length + 48*(v.map Fin.val).sum := by
 induction v with
 | nil => simp [stream,cost]
 | cons x v ih =>
   unfold stream at *
   rw [List.flatMap_cons,SizeH.cat,exactTile,ih]
   simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]
   omega
theorem exactPen (m : Nat) (v : List Digit) :
 wt (pen m v) = 6+(222+60*m)*v.length + 48*(v.map Fin.val).sum := by
 rw [pen,SizeH.a,SizeH.cat,oa,exactStream]
 simp only [Nat.add_mul,Nat.mul_assoc,Nat.mul_add]
 omega
theorem change (m : Nat) (x y : List Digit) (v w : Digit) (h : w.val=v.val+1) :
 nodes (Bare.strip (Seal145.close (pen m (x++w::y)))) =
 nodes (Bare.strip (Seal145.close (pen m (x++v::y)))) + 96 := by
 have a := SizeH.total (pen m (x++w::y))
 have b := SizeH.total (pen m (x++v::y))
 simp only [exactPen,List.length_append,List.length_cons,List.map_append,List.map_cons,
   List.sum_append,List.sum_cons] at a b
 omega
#print axioms change
end ExactDigit
