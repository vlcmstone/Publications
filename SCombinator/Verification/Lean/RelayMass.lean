import RelayMeasure
import RelayOrientation

namespace Relay.Homogeneous
open Forest Bare Growth Input

def render (a : Tree) : Forest → List Tree
  | nil => []
  | cons c r => Input.op a (render a c) :: render a r

theorem renderCat (a : Tree) (p q : Forest) :
    render a (cat p q) = render a p ++ render a q := by
  induction p with
  | nil => rfl
  | cons c r _ h => simp only [cat,render,h,List.cons_append]

theorem compiled (a : Tree) (n : Nat) :
    render a (compress n) = Input.mass a n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rw [compress,Input.mass]; rfl
    | 1 => rw [compress,Input.mass]; rfl
    | k+2 =>
      rw [compress,Input.mass]
      split
      · rw [render,render,ih _ (by omega)]
      · rw [renderCat,ih _ (by omega)]
        rfl

theorem sound (a : Tree) (n : Nat) :
    ∃ p, render a p = Input.mass a n ∧ Run p p (2*n) n :=
  ⟨_,compiled a n,supply n⟩

def lettersCount : Forest → Nat
  | nil => 0
  | cons c r => 1 + lettersCount c + lettersCount r
def charge : List Tree → Nat
  | [] => 0
  | t::ts => leaves t + 12 + charge ts

theorem joining (a : Tree) (v : List Tree) :
    leaves (Input.op a v) = leaves a + charge v := by
  induction v generalizing a with
  | nil => rfl
  | cons b r ih =>
    change leaves (Input.op (I a [Tree.S,OutputGuard.T,D3 b]) r) = _
    rw [ih,Orientation.install,charge]
    omega
theorem syntaxCost (a : Tree) (p : Forest) :
    charge (render a p) = (leaves a + 12) * lettersCount p := by
  induction p with
  | nil => simp [render,charge,lettersCount]
  | cons c r hc hr =>
    rw [render,charge,joining,hc,hr,lettersCount,Nat.mul_add,Nat.mul_add,Nat.mul_one]
    omega
theorem exactCharge (a : Tree) (n : Nat) :
    charge (Input.mass a n) = (leaves a + 12) * lettersCount (compress n) := by
  rw [← compiled,syntaxCost]

theorem catLength (p q : Forest) :
    lettersCount (cat p q) = lettersCount p + lettersCount q := by
  induction p with
  | nil => simp [cat,lettersCount]
  | cons c r _ h => simp [cat,lettersCount,h,Nat.add_assoc]

/-- At most two letters of syntax per binary place, counting descendants. -/
theorem logarithmic (k n : Nat) (h : n < 2 ^ k) : lettersCount (compress n) ≤ 2*k := by
  induction k generalizing n with
  | zero =>
    have e : n = 0 := by rw [Nat.pow_zero] at h; omega
    rw [e,compress,lettersCount]
  | succ k ih =>
    rw [Nat.pow_succ] at h
    match n with
    | 0 => rw [compress,lettersCount]; omega
    | 1 => rw [compress,lettersCount,lettersCount]; omega
    | i+2 =>
      rw [compress]
      split
      · rw [lettersCount,lettersCount]
        have e := ih ((i+1)/2) (by omega)
        omega
      · rw [catLength,lettersCount,lettersCount]
        cases i with
        | zero => rw [compress,lettersCount,lettersCount]; omega
        | succ j =>
          rw [compress]
          split
          · rw [lettersCount,lettersCount]
            have e := ih ((j+1)/2) (by omega)
            omega
          · omega

#print axioms Relay.Homogeneous.compiled
#print axioms Relay.Homogeneous.sound
#print axioms Relay.Homogeneous.joining
#print axioms Relay.Homogeneous.exactCharge
#print axioms Relay.Homogeneous.logarithmic
end Relay.Homogeneous
