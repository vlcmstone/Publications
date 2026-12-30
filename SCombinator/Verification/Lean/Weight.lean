import DualRun
namespace Weight
open Registers Head45 Head45.Term Return47 Routes60 Dir Indexed
variable {u p q : Term} {l r : Wd}
def block (k : Nat) := [give (k+1),g0,loan k]
theorem leftNeutral (k : Nat) (a : At u p q A (block k ++ l) r) :
    At u p q A l r := by
  have b := Routes60.left (w:=ls k) (i:=B) (ca (lg (giveA (k+1) a)))
  have c := drainL k b
  change At u p q B (ls k ++ l) (Indexed.os (k+1) ++ r) at c
  rw [show Indexed.os (k+1) = Indexed.os k ++ [a0] from List.replicate_succ',List.append_assoc] at c
  exact ra (pair k c)
theorem rightWeight (k : Nat)
    (a : At u p q B (ls (k+2) ++ l) (block k ++ r)) :
    At u p q B (ls k ++ (ls k ++ l)) r := by
  have b := rg (pair (k+1) (lb (giveB (k+1) a)))
  exact loanB k (drainL k (retain (i:=B) (w:=ls k) b))
theorem early (k i : Nat) (lt : i < k+2)
    (a : At u p q B (ls i ++ l) (block k ++ r)) : Respond u p q l := by
  have b := giveB (k+1) a
  cases i with
  | zero => exact ⟨_,b⟩
  | succ i =>
    have eq : Indexed.os (k+1) = Indexed.os i ++ a0 :: Indexed.os (k-i) := by
      rw [show k+1 = i + ((k-i)+1) by omega]
      exact addLs _ _ a0
    rw [eq,List.append_assoc] at b
    exact ⟨_,ra (pair i (lb b))⟩
def short : Edit → Wd
  | .incX => []
  | .decX => cut
  | .incY => [pay 1] ++ block 3
  | .decY => cut ++ [give 1] ++ block 3
theorem output (e : Edit) (a : At u p q A (short e ++ a0 :: l) r) :
    At u p q A l (out e ++ r) := by
  cases e with
  | incX => exact la a
  | decX => exact la (clear a)
  | incY => exact la (leftNeutral 3 (payA 1 a))
  | decY => exact la (leftNeutral 3 (giveA 1 (clear a)))
theorem charge (e : Edit) (a : At u p q B (ls 9 ++ l) (short e ++ a0 :: r)) :
    At u p q B (ls (match e with | .incX => 8 | .decX => 10 | _ => 9) ++ l) r := by
  cases e with
  | incX => exact lb (ra a)
  | decX => exact lb (ra (two a))
  | incY => exact lb (ra (rightWeight 3 (loanB 1 (lb (payB 1 a)))))
  | decY => exact lb (ra (rightWeight 3 (lb (ra (lb (giveB 1 (two a)))))))
#print axioms rightWeight
#print axioms early
#print axioms charge
#print axioms output
end Weight
