import ArticlePack

namespace ArticleErase
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleCoords ArticleDisplace ArticleSquare ArticleLane
open ArticleProducer ArticleDispatchEntry
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
noncomputable section

open ArticleCounter ArticleColumns ArticleBoot

open ArticlePath ArticlePack

def Stream (l w : Word) : Prop :=
  ∀ i, Tape.top (l.drop (8*i+5))=resident w i ∧
    Tape.top (l.drop (8*i+6))=ArticleSquare.bit w i ∧ Tape.top (l.drop (8*i+7))=false

theorem tail {l w : Word} {b : Bool} (h : Stream l (b::w)) : Stream (l.drop 8) w := by
  intro i
  have t := h (i+1)
  simp only [resident,ArticleSquare.bit,List.drop_succ_cons] at t
  rw [List.drop_drop,List.drop_drop,List.drop_drop]
  rw [show 8+(8*i+5)=8*(i+1)+5 by omega,show 8+(8*i+6)=8*(i+1)+6 by omega,
    show 8+(8*i+7)=8*(i+1)+7 by omega]
  exact t

theorem take (l r w : Word) (b : Bool) (h : Stream l (b::w)) :
    Path (face 508 l r) (face 508 (l.drop 8) (false::true::true::b::(z 4++r))) := by
  refine (clearFive l r).trans ?_
  have e : Tape.top (l.drop 5)=true := (h 0).1
  have u : Tape.top (l.drop 6)=b := (h 0).2.1
  have v : Tape.top (l.drop 7)=false := (h 0).2.2
  rw [show 6=5+1 by rfl,← List.drop_drop] at u
  rw [show 7=5+2 by rfl,← List.drop_drop] at v
  rw [show 8=5+3 by rfl,← List.drop_drop]
  cases d : l.drop 5 with
  | nil => rw [d] at e; cases e
  | cons a t =>
    rw [d] at e u v
    change a=true at e
    subst a
    rw [List.drop_succ_cons,List.drop_zero] at u
    rw [List.drop_succ_cons,List.drop_one] at v
    have z := triple t r b u v
    rw [List.drop_succ_cons,show t.drop 2=t.tail.tail by
      rw [← List.drop_one,← List.drop_one,List.drop_drop]]
    exact z

theorem collect (w l u r : Word) (h : Stream l w) :
    ∃ b t, Path (face 508 l (trail u r))
      (stage 6 (w.reverse++u) (false::b::false::t) r) := by
  induction w generalizing l u with
  | nil =>
    have e : Tape.top (l.drop 5)=false := (h 0).1
    obtain ⟨b,t,f⟩ := vacant _ (trail u r) e
    exact ⟨b,t,(clearFive l (trail u r)).trans f⟩
  | cons b w ih =>
    obtain ⟨e,t,g⟩ := ih (l.drop 8) (b::u) (tail h)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ⟨e,t,(take l (trail u r) w b h).trans g⟩

end
end ArticleErase
#print axioms ArticleErase.take
#print axioms ArticleErase.collect
