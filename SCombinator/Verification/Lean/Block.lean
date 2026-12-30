import Reader
namespace Block
open Matrix
set_option maxHeartbeats 3000000
def digit (a : Nat) (b : Bool) := 2*a+b.toNat
theorem fold (w : List Bool) (a : Nat) :
 w.reverse.foldl digit a = Tape.number w + 2^w.length*a := by
 induction w with
 | nil => simp [Tape.number]
 | cons x w ih =>
   rw [List.reverse_cons,List.foldl_append,ih,Tape.number,List.length_cons,Nat.pow_succ]
   simp [digit,Nat.mul_add,Nat.mul_comm,Nat.mul_left_comm,Nat.add_comm,Nat.add_left_comm]

theorem sequential (l : List (List Bool)) (a : Nat) :
 l.foldl (fun u w => w.foldl digit u) a = l.flatten.foldl digit a := by
 induction l generalizing a with
 | nil => rfl
 | cons z l ih => simp [ih]

theorem loads (l : List (List Bool)) (x : List Bool) (p : Nat)
 (e : l.flatten = List.replicate p false ++ x.reverse) :
 l.foldl (fun u w => w.foldl digit u) 0 = Tape.number x := by
 have b : (List.replicate p false).foldl digit 0 = 0 := by
   clear e
   induction p with
   | zero => rfl
   | succ p ih => rw [List.replicate_succ,List.foldl_cons]; exact ih
 rw [sequential,e,List.foldl_append,b,fold]; simp

variable {n k : Nat}
theorem budget (P : Program n k) (q : Fin n) (r c m : Nat)
 (h : (program P).length ≤ 3*r+10*c+m) :
 SizeH.nodes (seed P (q,fun _ => 0)) ≤ 2196*(3*r+10*c+m+2)^3 ∧
 (Halts P (q,fun _ => 0) ↔ ∃ z, Free.Path (seed P (q,fun _ => 0)) z ∧ Bare.D z = .yes) := by
 constructor
 · exact Nat.le_trans (Matrix.size P q)
     (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h _) _))
 · rw [Free.arbitrary]; exact Matrix.exact P _
#print axioms budget
#print axioms loads
end Block
