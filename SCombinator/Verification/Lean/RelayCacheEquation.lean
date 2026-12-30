import RelayCacheState

/- The search ignores the folded answer of its own root. Only queries
   after a positive number of steps can read a cached answer. -/
namespace Relay.Cache
open Bare Bare.Tree
open Question (DFA Cube)
open Tagged (Term)
open Tagged.Term
open Early (Opened Clear Seek)
open Inverse (gate Gate)
open DirectRead (Base base leaf)
open Horizon (Layer eval profile pick)
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
variable {n m j : Nat} {x y : Tree} {d : Term}
  {Q : DFA n m} {V : Tree → Cube n m} {A : Tree → Entry n m}

theorem sealed (b : Base n m) (t : Layer (Entry n m) j) :
    (prepare b t).cur.offer=
      if !(view b).cut && !(view b).on then pick probe go j (prepare b t).levels
      else immediate b := by
  simp only [prepare,Horizon.invariant]

theorem equation (Q : DFA n m) (j : Nat) (x : Tree) :
    (record Q j x).offer =
      if !(gate x).cut && !(gate x).on then
        pick probe go j (profile extend (record Q j) j (old x))
      else report Q (supply Q j) x := by
  rw [← levelsOK,record]
  obtain ⟨t,e⟩ := built Q j x
  rw [e,sealed,viewOK]
  rfl

theorem consistent (Q : DFA n m) :
    Consistent Q (supply Q 19) (record Q 19) := by
  refine ⟨readsOK Q 19,?_,?_⟩
  · intro x h
    rw [equation,ite_eq_left ((clearGate x).mpr h)]
    rfl
  · intro x h
    rw [equation,ite_eq_right (mt (clearGate x).mp h)]

#print axioms Relay.Cache.sealed
#print axioms Relay.Cache.equation
#print axioms Relay.Cache.consistent
end Relay.Cache
