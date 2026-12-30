import Weight
namespace Cycle
open DualRun Registers Head45 Head45.Term Return47 Routes60
def size : Term → Nat
 | S | atom _ => 1
 | ap a b => size a + size b + 1
theorem grow (r : Wd) (u : Term) : size u ≤ size (make r u) := by
  induction r generalizing u with
  | nil => exact Nat.le_refl _
  | cons a r ih =>
    refine Nat.le_trans ?_ (ih (install u (row a)))
    simp only [row,install,size]; omega
theorem smaller (e : Edit) (u : Term) :
    size u < size (nextWriter e u) := by
  unfold nextWriter Registers.write
  refine Nat.lt_of_lt_of_le ?_ (grow _ _)
  simp only [rows,List.cons_append,List.nil_append,install,checkX,pack,size]
  omega
theorem noLiteralRecursion (p : Nat → Term) (e : Nat → Edit)
    (link : ∀ i, p i = nextWriter (e i) (p (i+1))) : False := by
  have bound (n : Nat) : size (p n) + n ≤ size (p 0) := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      have lt : size (p (n+1)) < size (p n) := by
        conv => rhs; rw [link n]
        exact smaller _ _
      omega
  have := bound (size (p 0)+1)
  omega
#print axioms noLiteralRecursion
end Cycle
