import F50FullCharge
import F50Observable

/- A check on unfolded leaf counts from the observed parity word. Even
   increments have size at least two apart from the one flat step. The
   correction starts at the state AFTER validation, not at validation. -/
namespace Fixed50.LeafBound
open Bare Relay Free Physical
open Growth (leaves)
open Fixed50.Observable (state bits bitAt Event Never)
open Fixed50.Surcharge (ones)
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 12288

def unit (b : Bool) := bif b then 1 else 0
def debt (j k : Nat) := if j<k then 2 else 0

theorem single (x y : Nat) (h : x ≤ y) :
    y + unit (decide ((y-x)%2=1)) + (if y=x then 2 else 0) =
      x + 2*(1+(y-x-1)/2) := by
  by_cases d : (y-x)%2=1
  · rw [show decide ((y-x)%2=1) = true from decide_eq_true d]
    change y + 1 + (if y=x then 2 else 0) = _
    split <;> omega
  · rw [show decide ((y-x)%2=1) = false from decide_eq_false d]
    change y + 0 + (if y=x then 2 else 0) = _
    split <;> omega

theorem count (w : Word) (b : Bool) : ones (w++[b]) = ones w + unit b := by
  induction w with
  | nil => simp [ones,unit]
  | cons c w ih => rw [List.cons_append,ones,ih,ones,Nat.add_assoc]

theorem next (a : Tree) (i : Nat) :
    ones (bits a (i+1)) = ones (bits a i) + unit (bitAt a i) := by
  rw [bits,List.range_succ,List.map_append,List.map_singleton,count]
  rfl

theorem atSeed (w : Word) : leaves (seed w) = 657515 + 324*w.length := by
  have n := (measures w).1
  have e := Growth.nodes (seed w)
  omega

variable {a : Tree} {j : Nat} {y : Word}

def Account (a : Tree) (k correction : Nat) :=
  ∃ q : Nat, leaves (state a k) + ones (bits a k) + correction = leaves a + 2*(k+q)

theorem balance (p : Main.PhysicalLaw a) (j k : Nat)
    (h : ∀ i, i < k → (leaves (state a (i+1)) = leaves (state a i) ↔ i=j)) :
    Account a k (debt j k) := by
  induction k with
  | zero =>
    refine ⟨0,?_⟩
    simp [bits,state,ones,debt,orbit]
  | succ k ih =>
    obtain ⟨q,g⟩ := ih (fun i z => h i (by omega))
    have u := Delta.monotone (headStep (Observable.trajectory p k).2.2.1)
    have f := single _ _ u
    have d := h k (by omega)
    have c : debt j (k+1) = debt j k +
        (if leaves (state a (k+1)) = leaves (state a k) then 2 else 0) := by
      unfold debt
      split_ifs <;> omega
    refine ⟨q + (leaves (state a (k+1))-leaves (state a k)-1)/2,?_⟩
    rw [next,c,bitAt]
    omega

theorem success (p : Main.PhysicalLaw a) (h : Event a y j) (k : Nat) :
    Account a k (debt j k) :=
  balance p j k (fun i _ => h.2.2.1 i)

theorem divergent (p : Main.PhysicalLaw a) (h : Never a) (k : Nat) :
    Account a k 0 := by
  have g : debt k k = 0 := by simp [debt]
  rw [← g]
  apply balance p
  intro i hi
  have f := (h.2 i).1
  omega

theorem validation (p : Main.PhysicalLaw a) (h : Event a y j) :
    leaves a + 2*j ≤ leaves (state a j) + ones (bits a j) ∧
    leaves (state a (j+1)) = leaves (state a j) ∧ bitAt a j = false := by
  obtain ⟨q,f⟩ := success p h j
  rw [show debt j j = 0 by simp [debt]] at f
  have e := (h.2.2.1 j).mpr rfl
  exact ⟨by omega,e,by simp [bitAt,e]⟩

end

#print axioms Fixed50.LeafBound.single
#print axioms Fixed50.LeafBound.count
#print axioms Fixed50.LeafBound.next
#print axioms Fixed50.LeafBound.atSeed
#print axioms Fixed50.LeafBound.balance
#print axioms Fixed50.LeafBound.success
#print axioms Fixed50.LeafBound.divergent
#print axioms Fixed50.LeafBound.validation
end Fixed50.LeafBound
