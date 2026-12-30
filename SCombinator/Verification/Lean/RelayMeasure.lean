import Init

/- A forest of homogeneous letters. A node stores a forest of installed
   children, followed by its siblings. No normal-form condition on either.
   The roles of the two stacks are exchanged for the dual letter. -/
namespace Relay.Homogeneous
inductive Forest where
  | nil
  | cons (kids rest : Forest)
open Forest

def cat : Forest → Forest → Forest
  | nil,r => r
  | cons c t,r => cons c (cat t r)
def cost : Forest → Nat
  | nil => 0
  | cons c r => 1 + 2 * cost c + cost r
def main : Forest → Nat
  | nil => 0
  | cons c r => 1 + cost c + main r
def echo : Forest → Nat
  | nil => 0
  | cons c r => cost c + echo r

theorem balance (p : Forest) : main p + echo p = cost p := by
  induction p with
  | nil => rfl
  | cons c r _ h => simp only [main,echo,cost]; omega

theorem add (p q : Forest) :
    cost (cat p q) = cost p + cost q ∧
    main (cat p q) = main p + main q ∧
    echo (cat p q) = echo p + echo q := by
  induction p with
  | nil => simp [cat,cost,main,echo]
  | cons c r _ h =>
    obtain ⟨a,b,d⟩ := h
    simp [cat,cost,main,echo,a,b,d,Nat.add_assoc]

/-- First stack on the main side, second on the returning side.
    Keep the arbitrary continuation below the two forests out of these rules.
    Counters count individual reads and external requests respectively. -/
inductive Run : Forest → Forest → Nat → Nat → Prop where
  | done : Run nil nil 0 0
  | inner {p c r i j} : Run (cat c p) (cat c r) i j →
      Run p (cons c r) (i+1) j
  | outer {p c i j} : Run (cat c p) (cat c nil) i j →
      Run (cons c p) nil (i+1) (j+1)

theorem counts {p q i j} (r : Run p q i j) :
    i = cost p + cost q ∧ j = main p + echo q := by
  induction r with
  | done => exact ⟨rfl,rfl⟩
  | @inner p c r i j _ h =>
    obtain ⟨x,y⟩ := h
    rw [(add c p).1,(add c r).1] at x
    rw [(add c p).2.1,(add c r).2.2] at y
    have e := balance c
    simp only [cost,echo]; constructor <;> omega
  | @outer p c i j _ h =>
    obtain ⟨x,y⟩ := h
    rw [(add c p).1,(add c nil).1] at x
    rw [(add c p).2.1,(add c nil).2.2] at y
    have e := balance c
    simp only [cost,main,echo] at x y ⊢
    constructor <;> omega

theorem finite (p q : Forest) :
    Run p q (cost p + cost q) (main p + echo q) := by
  suffices h : ∀ n p q, cost p + cost q ≤ n → ∃ i j, Run p q i j by
    obtain ⟨i,j,r⟩ := h _ p q (Nat.le_refl _)
    obtain ⟨a,b⟩ := counts r
    rw [← a,← b]
    exact r
  intro n
  induction n with
  | zero =>
    intro x y h
    cases y with
    | cons => simp only [cost] at h; omega
    | nil =>
      cases x with
      | cons => simp only [cost] at h; omega
      | nil => exact ⟨0,0,.done⟩
  | succ n ih =>
    intro x y h
    cases y with
    | cons c r =>
      obtain ⟨i,j,z⟩ := ih (cat c x) (cat c r) (by
        rw [(add c x).1,(add c r).1]
        simp only [cost] at h
        omega)
      exact ⟨i+1,j,.inner z⟩
    | nil =>
      cases x with
      | nil => exact ⟨0,0,.done⟩
      | cons c t =>
        obtain ⟨i,j,z⟩ := ih (cat c t) (cat c nil) (by
          rw [(add c t).1,(add c nil).1]
          simp only [cost] at h ⊢
          omega)
        exact ⟨i+1,j+1,.outer z⟩

theorem identical (p : Forest) :
    Run p p (2 * cost p) (cost p) := by
  have h := finite p p
  rw [balance] at h
  rw [show 2 * cost p = cost p + cost p by omega]
  exact h

def compress : Nat → Forest
  | 0 => nil
  | 1 => cons nil nil
  | n+2 =>
    if (n+2)%2=1 then cons (compress ((n+1)/2)) nil
    else cat (compress (n+1)) (cons nil nil)
termination_by n => n
decreasing_by all_goals omega

theorem weight (n : Nat) : cost (compress n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rw [compress,cost]
    | 1 => rw [compress]; rfl
    | k+2 =>
      rw [compress]
      split
      · rw [cost,ih _ (by omega),cost]
        omega
      · rw [(add _ _).1,ih _ (by omega),cost,cost]
theorem supply (n : Nat) : Run (compress n) (compress n) (2*n) n := by
  have h := identical (compress n)
  rw [weight] at h
  exact h

#print axioms Relay.Homogeneous.balance
#print axioms Relay.Homogeneous.add
#print axioms Relay.Homogeneous.counts
#print axioms Relay.Homogeneous.finite
#print axioms Relay.Homogeneous.identical
#print axioms Relay.Homogeneous.weight
#print axioms Relay.Homogeneous.supply
end Relay.Homogeneous
