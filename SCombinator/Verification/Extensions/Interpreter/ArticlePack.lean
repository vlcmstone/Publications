import ArticlePath
import ArticleStroke

namespace ArticlePack
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleCoords ArticleDisplace ArticleSquare ArticleLane
open ArticleProducer ArticleDispatchEntry
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192
noncomputable section

open ArticleCounter ArticleColumns ArticleBoot

open ArticlePath

def save (b : Bool) : Label := if b then 735 else 708

theorem clearFive (l r : Word) :
    Path (face 508 l r) (face 677 (l.drop 5) (z 5++r)) :=
  walk (ArticleStroke.free 508 (z 5) [678,681,679,680,677] 677 (by decide +kernel) l r)

theorem triple (l r : Word) (b : Bool) (e : Tape.top l=b) (o : Tape.top l.tail=false) :
    Path (face 677 (true::l) (z 5++r))
      (face 508 l.tail.tail (false::true::true::b::(z 4++r))) := by
  refine Path.prepend 695 true false
    (show ArticleTable.slotMatches 677 1 1 0 695=true by decide +kernel) ?_
  have h : Path (face 695 l (true::(z 5++r)))
      (face (save b) (false::true::true::l.tail) (z 4++r)) :=
    walk (ArticleMotion.checked _ (save b) true true 1 0
      (show ArticleTable.check ⟨695,(Tape.top l).toNat,1,1,2,0,(save b).val⟩=true by
        rw [e]; cases b <;> decide +kernel)
      ⟨(fun h => nomatch h),trivial⟩)
  refine h.trans ?_
  have p := ArticleMotion.checked (face (save b) (false::true::true::l.tail) (z 4++r))
      508 b false 3 0
      (show ArticleTable.check ⟨(save b).val,0,b.toNat,0,4,0,508⟩=true by
        cases b <;> decide +kernel)
      ⟨(fun t => nomatch t),(fun t => nomatch t),(fun t => nomatch t),trivial⟩
  change Walk _ _ (face 508 l.tail.tail (Tape.top l.tail::true::true::b::(z 4++r))) at p
  rw [o] at p
  exact walk p

theorem vault (l r : Word) :
    Path (face 806 l r)
      (position 193 (true::false::Tape.top l.tail.tail::false::l.tail.tail.tail.tail) r) := by
  refine Path.prepend 810 true false
    (show ArticleTable.slotMatches 806 (Tape.top l).toNat 1 0 810=true by
      cases Tape.top l <;> decide +kernel) ?_
  have h : Path (face 810 l.tail (true::r))
      (face 771 l.tail.tail.tail (Tape.top l.tail.tail::false::true::r)) :=
    walk (ArticleMotion.checked _ 771 false false 1 0
      (show ArticleTable.check ⟨810,(Tape.top l.tail).toNat,0,0,2,0,771⟩=true by
        cases Tape.top l.tail <;> decide +kernel)
      ⟨(fun a => nomatch a),trivial⟩)
  refine h.trans ?_
  exact walk (ArticleMotion.checked _ 193 false true 3 0
    (show ArticleTable.check ⟨771,(Tape.top l.tail.tail.tail).toNat,0,1,4,0,193⟩=true by
      cases Tape.top l.tail.tail.tail <;> decide +kernel)
    ⟨(fun a => nomatch a),(fun a => nomatch a),(fun a => nomatch a),trivial⟩)

theorem vacant (l r : Word) (e : Tape.top l=false) :
    ∃ b t, Path (face 677 l (z 5++r))
      (position 193 (true::false::b::false::t) (z 6++r)) := by
  refine ⟨Tape.top l.tail.tail.tail,l.tail.tail.tail.tail.tail,Path.prepend 806 false false
    (show ArticleTable.slotMatches 677 (Tape.top l).toNat 0 0 806=true by
      rw [e]; decide +kernel) ?_⟩
  exact vault l.tail (z 6++r)

end
end ArticlePack
#print axioms ArticlePack.clearFive
#print axioms ArticlePack.triple
#print axioms ArticlePack.vacant
