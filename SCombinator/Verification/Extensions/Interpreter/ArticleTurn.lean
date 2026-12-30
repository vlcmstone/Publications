import ArticleSpace

namespace ArticleTurn
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleCoords ArticleDisplace ArticleSquare ArticleLane
open ArticleProducer ArticleDispatchEntry
set_option maxHeartbeats 4100000
set_option maxRecDepth 8192
noncomputable section

open ArticleCounter ArticleColumns ArticleBoot

open ArticlePath ArticleStroke ArticleSpace

theorem limit (l r : Word) :
    Path (face 698 l r) (position 181 (false::false::l.tail.tail) r) := by
  refine Path.prepend 690 false false
    (show ArticleTable.slotMatches 698 (Tape.top l).toNat 0 0 690=true by
      cases Tape.top l <;> decide +kernel) ?_
  exact walk (ArticleMotion.checked _ 181 false true 1 0
    (show ArticleTable.check ⟨690,(Tape.top l.tail).toNat,0,1,2,0,181⟩=true by
      cases Tape.top l.tail <;> decide +kernel) ⟨(fun h => nomatch h),trivial⟩)

theorem rewind (w l r : Word) :
    Path (position 181 l (pair w++false::true::r))
      (position 193 (true::false::((pair w).reverse++l)) r) := by
  induction w generalizing l with
  | nil =>
    exact walk (ArticleMotion.checked _ 193 false true 1 0
      (show ArticleTable.check ⟨181,0,0,1,2,0,193⟩=true by decide +kernel)
      ⟨(fun h => nomatch h),trivial⟩)
  | cons a w ih =>
    have e : pair (a::w)=true::a::pair w := rfl
    rw [e,List.reverse_cons,List.reverse_cons,List.append_assoc,List.append_assoc]
    have m : Path (position 181 l (true::a::(pair w++false::true::r)))
        (position 181 (a::true::l) (pair w++false::true::r)) :=
      walk (ArticleMotion.checked _ 181 true true 1 0
        (show ArticleTable.check ⟨181,1,1,1,2,0,181⟩=true by decide +kernel)
        ⟨(fun h => nomatch h),trivial⟩)
    exact m.trans (ih _)

theorem extend (a : Bool) (v : Word) : encoded (a::v)=block a++encoded v := by
  simp [encoded,block,pair,Input.raw]

theorem prepend (a e : Bool) (v l r : Word) :
    ∃ t, Path (face (gap (some a)) (true::false::((encoded v).reverse++e::false::l)) r)
       (position 193 (true::false::((encoded (a::v)).reverse++false::false::t)) r) := by
  let t := (e::false::l).drop (block a).length
  refine ⟨t.tail.tail, (room (some a) (v.flatMap LinearBridge.block) e l r).trans ?_⟩
  refine (walk (ArticleStroke.write a e l (encoded v++false::true::r))).trans ?_
  refine (limit t _).trans ?_
  rw [← List.append_assoc,← extend]
  exact rewind _ _ _

theorem land (l r : Word) :
    Path (face 804 l r) (position 664 (Tape.top l::l.tail) r) := by
  refine Path.prepend 664 (Tape.top l) true
    (show ArticleTable.slotMatches 804 (Tape.top l).toNat (Tape.top l).toNat 1 664=true by
      cases Tape.top l <;> decide +kernel) ?_
  exact Path.refl _

end
end ArticleTurn
#print axioms ArticleTurn.rewind
#print axioms ArticleTurn.prepend
#print axioms ArticleTurn.land
