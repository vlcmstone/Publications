import Std

/- Appendix D. Counts are binary moves between the specified boundaries.
   A derivation from components keeps the unbounded sum separate from the
   refinement of the actual transition table. -/
namespace ArticleClosing
abbrev Word := List Bool

def digitCost (k : Nat) :=
  (10+8*k)+(12+8*k)+(26*k+1)+(26+3)+(26*k+28)
def transfers : Nat → Nat
  | 0 => 0
  | k+1 => transfers k + digitCost k
def finalSearch (r : Nat) := (8*r+8)+(8*r+10)+(26*r+1)+53
def conversion (r : Nat) := 12*r+13 + transfers r + finalSearch r

theorem sum (r : Nat) : transfers r = 34*r*r + 46*r := by
  induction r with
  | zero => rfl
  | succ k ih =>
    rw [transfers, ih]
    simp only [digitCost, Nat.mul_add, Nat.add_mul, Nat.mul_one]
    omega

theorem exactMoves (r : Nat) : conversion r = 34*r*r + 100*r + 85 := by
  rw [conversion, sum, finalSearch]
  omega

/-- All terminal and leading zeros are retained, even for empty input. -/
def move : Word → Word → Word
  | [], v => v
  | b::u, v => move u (b::v)
theorem suffix (u v : Word) : move u v = u.reverse ++ v := by
  induction u generalizing v with
  | nil => simp [move]
  | cons b u ih => simp [move, ih, List.reverse_cons, List.append_assoc]
theorem complete (w : Word) : move w.reverse [] = w := by simp [suffix]
theorem step (u v : Word) (b : Bool) :
    (u ++ [b]) ++ v = u ++ (b :: v) ∧ u.length < (u ++ [b]).length := by simp
end ArticleClosing
#print axioms ArticleClosing.exactMoves
#print axioms ArticleClosing.complete
#print axioms ArticleClosing.step
