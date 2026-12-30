import ArticleHalt
import ArticleErase
import ArticleDrain

namespace ArticleFinish
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleCoords ArticleDisplace ArticleSquare ArticleLane
open ArticleProducer ArticleDispatchEntry
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
noncomputable section

open ArticleCounter ArticleColumns ArticleBoot

open ArticlePath ArticleHalt ArticleOrder ArticleErase

variable {n : Nat} (P : Program n) (x : Word) (s : State n)

theorem stream (c : C) (h : Fits (located P s) (below P x s) 508 1 c) :
    Stream (c.a::c.left) s.log := by
  intro i
  have e (k : Nat) : Tape.top ((c.a::c.left).drop (k+1))=located P s (k+2) := by
    rw [List.drop_succ_cons,h.left]
    congr 1; omega
  rw [e (8*i+4),e (8*i+5),e (8*i+6)]
  unfold located
  rw [show 8*i+6+2=8*(i+1) by omega,lane6,lane7,lane0,behind]
  exact ⟨rfl,rfl,rfl⟩

theorem finish (c : C) (h : R P x s c) (absent : P s.q s.a=none) :
    ∃ k y, Walk c k y ∧ End y s.log := by
  obtain ⟨u,a,g⟩ := atEnd P x s c h absent
  obtain ⟨r,e⟩ := ArticleHalt.suffix P x s
  have p := stream P x s u g
  obtain ⟨b,t,f⟩ := collect s.log (u.a::u.left) [] r p
  have same : face 508 (u.a::u.left) (trail [] r)=u := by
    have right : u.right=true::false::r := by rw [g.right,e];rfl
    change Tape.Cfg.mk _ u.a u.left (true::false::r)=u
    rw [← g.state,← right]
  rw [same,List.append_nil] at f
  obtain ⟨y,z,d⟩ := ArticleDrain.close s.log b t r
  obtain ⟨k,w⟩ := a.trans (f.trans z)
  exact ⟨k,y,w,d⟩

end
end ArticleFinish
#print axioms ArticleFinish.stream
#print axioms ArticleFinish.finish
