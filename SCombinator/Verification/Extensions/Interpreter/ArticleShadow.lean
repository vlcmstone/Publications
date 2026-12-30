import ArticleDispatchEntry

/- Negative positions. The last temporary data bit is read by reset
   and immediately replaced by the new guard, even when it is zero.
   Thus the interval between the two markers stores only a length. -/
namespace ArticleShadow
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleBoot ArticleColumns
open ArticleCounter ArticleDispatchEntry
set_option maxHeartbeats 2700000
set_option maxRecDepth 8192
noncomputable section

def home (b : Bool) : Fin 828 := if b then 554 else 70
def base (b : Bool) : Fin 828 := if b then 10 else 2
def guardQ (b : Bool) : Fin 828 := if b then 440 else 31
def send (b : Bool) : Fin 828 := if b then 586 else 240

theorem zeros (n : Nat) (r : Word) : z n ++ false::r = z (n+1) ++ r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show z (n+1+1)=false::z (n+1) by rw [z,List.replicate_succ];rfl,
      show z (n+1)=false::z n by rw [z,List.replicate_succ];rfl]
    exact congrArg (List.cons false) ih

theorem along (q : Fin 828) (n : Nat) (l r : Word)
    (test : ArticleTable.slotMatches q.val 0 0 1 q.val=true) :
    Walk (position q l (z n ++ true::r)) n (position q (z n++l) (true::r)) := by
  induction n generalizing l with
  | zero => exact .done _
  | succ n ih =>
    rw [show z (n+1) ++ true::r=false::(z n++true::r) by
      rw [z,List.replicate_succ];rfl,← zeros]
    refine single q false true test ?_
    exact ih (false::l)

theorem across (q : Fin 828) (n : Nat) (l r : Word)
    (test : ArticleTable.slotMatches q.val 0 0 0 q.val=true) :
    Walk (face q (z n ++ true::l) r) n (face q (true::l) (z n++r)) := by
  induction n generalizing r with
  | zero => exact .done _
  | succ n ih =>
    rw [show z (n+1) ++ true::l=false::(z n++true::l) by
      rw [z,List.replicate_succ];rfl,← zeros]
    refine single q false false test ?_
    exact ih (false::r)

theorem mark (b : Bool) (l : Word) :
    Walk (position (guardQ b) l [true]) 4 (face 44 (false::l) [true]) := by
  refine single (send b) false true
    (show ArticleTable.slotMatches (guardQ b).val 1 0 1 (send b).val=true by
      cases b <;> decide +kernel) ?_
  refine single 229 b false
    (show ArticleTable.slotMatches (send b).val 0 b.toNat 0 229=true by
      cases b <;> decide +kernel) ?_
  refine single 290 false true
    (show ArticleTable.slotMatches 229 0 0 1 290=true by decide +kernel) ?_
  refine single 44 true false
    (show ArticleTable.slotMatches 290 b.toNat 1 0 44=true by cases b <;> decide +kernel) ?_
  exact .done _

theorem returnToBase (a m : Nat) (l : Word) :
    Walk (face 44 (false::(z m++true::(z a++true::l))) [true]) (m+1+1+(a+1))
      (face 125 l (true::(z a++true::(z (m+1)++[true])))) := by
  rw [show false::(z m++true::(z a++true::l))=z (m+1)++true::(z a++true::l) by
    rw [show z (m+1)=false::z m by rw [z,List.replicate_succ];rfl];rfl,
    show m+1+1+(a+1)=m+1+(a+1+1) by omega]
  refine concat (across 44 (m+1) _ _ (by decide +kernel)) ?_
  refine single 3 true false
    (show ArticleTable.slotMatches 44 1 1 0 3=true by decide +kernel) ?_
  refine concat (across 3 a (l) (true::(z (m+1)++[true])) (by decide +kernel)) ?_
  exact single 125 true false
    (show ArticleTable.slotMatches 3 1 1 0 125=true by decide +kernel) (.done _)

theorem append (a : Nat) (w l : Word) (b : Bool) :
    Walk (face (home b) (true::l) (shadow a w)) (2*a+2*w.length+9)
      (face 125 l (true::shadow a (w++[b]))) := by
  let m := w.length
  have t : ArticleTable.slotMatches (base b).val 0 0 1 (base b).val=true := by
    cases b <;> decide +kernel
  have u : ArticleTable.slotMatches (guardQ b).val 0 0 1 (guardQ b).val=true := by
    cases b <;> decide +kernel
  unfold shadow
  rw [List.length_append,show [b].length=1 from rfl,
    show 2*a+2*w.length+9=(a+((m+(4+(m+1+1+(a+1))))+1))+1 by unfold m;omega]
  refine single (base b) true true
    (show ArticleTable.slotMatches (home b).val 1 1 1 (base b).val=true by
      cases b <;> decide +kernel) ?_
  refine concat (along _ a (true::l) (z m++[true]) t) ?_
  refine single (guardQ b) true true
    (show ArticleTable.slotMatches (base b).val 1 1 1 (guardQ b).val=true by
      cases b <;> decide +kernel) ?_
  refine concat (along _ m (true::(z a++true::l)) [] u) ?_
  exact concat (mark b _) (returnToBase a m l)

end
end ArticleShadow
#print axioms ArticleShadow.mark
#print axioms ArticleShadow.append
