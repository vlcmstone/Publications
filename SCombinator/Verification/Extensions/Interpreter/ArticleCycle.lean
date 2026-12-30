import ArticleOrder
import ArticleWrite
import ArticleJournal
import ArticleCounterRun

namespace ArticleCycle
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleCoords ArticleDisplace ArticleSquare ArticleLane
open ArticleProducer ArticleDispatchEntry
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
noncomputable section

open ArticleBits ArticleOrder

variable {n : Nat} (P : Program n) (x : Word) (s : State n) (a : Action n)

def poised :=
  ArticleJournal.area (hot (ArticleProducer.takeStep s a).left.length)
    (ArticleSquare.bit (data (ArticleProducer.takeStep s a))) (hot (index P s+5))
    (ArticleSquare.bit (code P)) s.log

theorem fields
    (seg : Has (ArticleSquare.bit (code P)) (index P s) (record (some a))) :
    Trip (located P s) 285 (8*index P s+5) (poised P s a) (ArticleEvent.rewindQ a.emit) 0 ∧
    Has (ArticleSquare.bit (code P)) (index P s+5) (List.replicate a.dest.val true ++ [false]) := by
  simp only [ArticleProducer.record,List.cons_append,List.nil_append] at seg
  refine ⟨?_,seg.rest.rest.rest.rest.rest⟩
  have move := ArticleWrite.perform (ArticleSquare.bit (data s)) (ArticleSquare.bit (code P))
    (resident s.log) (ArticleSquare.bit s.log) s.left.length (index P s) a.write a.right
    seg.head seg.rest.head seg.rest.rest.head
  have e : ArticleWrite.step s.left.length a.right=(ArticleProducer.takeStep s a).left.length :=
    (ArticleProducer.update s a).2.2.symm
  rw [ArticleBits.writeData,e] at move
  refine move.trans ?_
  exact ArticleEvent.prepare _ _ _ _ _ _ (index P s+3) a.emit
    seg.rest.rest.rest.head seg.rest.rest.rest.rest.head

theorem cycle (y : C) (h : R P x s y) (active : P s.q s.a=some a) :
    ∃ k z, Walk y (k+1) z ∧ R P x (ArticleProducer.takeStep s a) z := by
  have v := (canonical P x s y).mp h
  obtain ⟨path,seg⟩ := readAt P s
  rw [active] at seg
  obtain ⟨m,c,w,g⟩ := positive v path (by decide)
  obtain ⟨move,unary⟩ := fields P s a seg
  obtain ⟨i,u,l,r⟩ := move _ _ g
  let next := ArticleProducer.takeStep s a
  let H := hot next.left.length
  let T := ArticleSquare.bit (data next)
  let A := 52*(code P).length+26*x.length+78
  obtain ⟨j,t,emit,ready⟩ := ArticleJournal.publish H T (hot (index P s+5))
    (ArticleSquare.bit (code P)) s.log A a.emit _ r
  have eq : next.log=s.log ++ a.emit.toList := (ArticleProducer.update s a).2.1
  rw [← eq] at ready
  obtain ⟨k,z,land,final⟩ := ArticleCounterRun.dispatch P H T (resident next.log)
    (ArticleSquare.bit next.log) a.dest (index P s+5) unary _ _ ready
  have u' := concat w (concat l (concat emit land))
  rw [show m+1+(i+(j+k))=m+(i+(j+k))+1 by omega] at u'
  refine ⟨_,z,u',(canonical P x next z).mpr ?_⟩
  rw [ArticleBits.view,show next.q=a.dest from (ArticleProducer.update s a).1]
  exact final

end
end ArticleCycle
#print axioms ArticleCycle.fields
#print axioms ArticleCycle.cycle
