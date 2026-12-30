import F50Results

/- The observation record supplies a word of 64 parities, silence on
   the first 63 positions and validation on the last. No letter of
   the answer is used to infer a state. -/
namespace ArticleWitness
open Fixed50.AlarmMealy Fixed50.AlarmRank
open Relay.Product (small read)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def window : List Bool :=
  let n : Nat := 0b0110001100110000100010001000001000110011111100010011111111101111
  (List.range 64).map (fun i => (n >>> (63-i)) % 2 == 1)

def observed : List Nat := List.replicate 63 0 ++ [3]

def advance : Nat → List Bool → Nat
 | q,[] => q
 | q,b::w => advance (target q b) w

theorem physicalState (q : Base) (w : List Bool) :
    (finish table q w).val = advance q.val w := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih => exact ih (go q b)

def starts :=
  ((List.range 106).map (·+1)).filter (fun q => read small q window == observed)

def afterSix := advance (starts.headD 0) (window.take 6)

theorem check : starts.length=8 ∧
    starts.all (fun q => advance q (window.take 6) == afterSix) = true ∧
    advance afterSix ((window.drop 6).take 57)=102 ∧
    code 102 true=3 ∧ target 102 true=104 := by decide +kernel

theorem synchronized (q : Base) (h : run table q window = observed) :
    (finish table q (window.take 6)).val = afterSix := by
  rw [physicalState]
  rw [Fixed50.AlarmMealy.identity] at h
  have mem : q.val ∈ starts := by
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨q.val-1,?_,?_⟩,beq_iff_eq.mpr h⟩
    · have f := q.property
      rw [List.mem_range]
      omega
    · have f := q.property
      change q.val-1+1=q.val
      omega
  exact beq_iff_eq.mp (List.all_eq_true.mp check.2.1 q.val mem)

theorem continuation (a b : Base) (f : run table a window=observed)
    (g : run table b window=observed) (w : List Bool) :
    run table (finish table a (window.take 6)) w =
    run table (finish table b (window.take 6)) w := by
  have t : finish table a (window.take 6) = finish table b (window.take 6) :=
    Subtype.ext ((synchronized a f).trans (synchronized b g).symm)
  rw [t]

theorem sameLastInput :
    code 62 false=1 ∧ code 93 false=2 ∧ target 62 false=1 ∧ target 93 false=1 := by
  decide +kernel
end ArticleWitness
#print axioms ArticleWitness.physicalState
#print axioms ArticleWitness.check
#print axioms ArticleWitness.synchronized
#print axioms ArticleWitness.continuation
#print axioms ArticleWitness.sameLastInput
