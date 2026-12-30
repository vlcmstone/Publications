import RelayProduct

/- Validity of every successor, including transitions outside the grammar.
   No assertion of minimality or of global equivalence of the tables. -/
namespace Relay.Capacity
open Product
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
abbrev valid (t n q : Nat) (b : Bool) :=
  let r := unit t q b / 4
  0 < r ∧ r ≤ n
def test (t n : Nat) : Nat → Bool
  | 0 => true
  | q+1 => test t n q &&
    ((decide (0 < unit t (q+1) false / 4 ∧ unit t (q+1) false / 4 ≤ n)) &&
     (decide (0 < unit t (q+1) true / 4 ∧ unit t (q+1) true / 4 ≤ n)))

theorem inside {n t q : Nat} (h : test t n n = true)
    (lo : 0<q) (hi : q≤n) (b : Bool) : valid t n q b := by
  suffices a : ∀ k, test t n k = true → q≤k → valid t n q b from a n h hi
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro d e
    rw [test,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at d
    by_cases f : q=k+1
    · subst q; cases b
      · exact d.2.1
      · exact d.2.2
    · exact ih d.1 (by omega)

theorem sizes : test small 106 106 = true ∧ test large 111 111 = true ∧
    test word 97 97 = true := by
  exact ⟨by rfl',by rfl',by rfl'⟩

abbrev State (n : Nat) := {q : Nat // 0<q ∧ q≤n}
def scan {t n : Nat} (h : test t n n = true) : State n → List Bool → List Nat
  | _,[] => []
  | q,b::w => unit t q.val b % 4 ::
      scan h ⟨unit t q.val b / 4,inside h q.property.1 q.property.2 b⟩ w

theorem correct {t n : Nat} (h : test t n n = true) (q : State n) (w : List Bool) :
    scan h q w = read t q.val w := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih => rw [scan,Product.read,ih]
theorem fixed (w : List Bool) : scan sizes.1 ⟨1,by decide⟩ w = read small 1 w :=
  correct sizes.1 _ w
#print axioms Relay.Capacity.inside
#print axioms Relay.Capacity.sizes
#print axioms Relay.Capacity.correct
#print axioms Relay.Capacity.fixed
end Relay.Capacity
