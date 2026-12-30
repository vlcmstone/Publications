import ArticleHome
import ArticleOrder
import ArticlePath

namespace ArticleHalt
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleCoords ArticleDisplace ArticleSquare ArticleLane
open ArticleProducer ArticleDispatchEntry
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
noncomputable section

open ArticleCounter ArticleColumns ArticleBoot

open ArticlePath ArticleOrder
variable (h t p j v : Ray)
theorem leave (i : Nat) (e : p i=false) :
    Trip (grid off h t off p j v) 285 (8*i+5) (grid off h t off p j v) 737 (8*i) := by
  refine sameTo (d:=true) (k:=4) (m:=9) (by intro;omega) (by change 8*i+5-5 = _; omega) ?_ ?_
  · rw [lane5,e]
    decide +kernel
  · exact ⟨(fun _ => by change (grid off h t off p j v) (8*i+5-1)=false; rw [show 8*i+5-1=8*i+4 by omega,lane4]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t off p j v) (8*i+5-1-1-1-1)=false; rw [show 8*i+5-1-1-1-1=8*i+1 by omega,lane1]; rfl),trivial⟩

theorem enter :
    Trip (grid off h t off p j v) 737 (8*0) (grid off h t off p j v) 508 (8*0+1) := by
  refine sameTo (d:=false) (k:=0) (m:=0) (by intro z; cases z) (by change 8*0+1 = _; omega) ?_ ?_
  · rw [lane0,hit]
    decide +kernel
  · exact trivial

theorem stop (i : Nat) (e : p i=false) :
    Trip (grid off h t off p j v) 285 (8*i+5)
      (grid off h t off p j v) 508 1 := by
  refine (leave _ _ _ _ _ i e).trans ?_
  refine (ArticleHome.free _ _ _ _ _ _ _ 737 i (by decide +kernel)).trans ?_
  exact enter _ _ _ _ _

variable {n : Nat}
theorem atEnd (P : Program n) (x : Word) (s : State n) (y : C)
    (h : R P x s y) (absent : P s.q s.a=none) :
    ∃ c, Path y c ∧ Fits (located P s) (below P x s) 508 1 c := by
  obtain ⟨pick,seg⟩ := readAt P s
  rw [absent] at seg
  have act := pick.trans (stop _ _ _ _ _ (index P s) (ArticleBits.Has.head seg))
  obtain ⟨_,c,u,k⟩ := act _ _ ((canonical P x s y).mp h)
  exact ⟨c,walk u,k⟩

theorem suffix (P : Program n) (x : Word) (s : State n) :
    ∃ r, below P x s=false::r := by
  unfold below shadow
  rw [show 52*(code P).length+26*x.length+78 =
    (52*(code P).length+26*x.length+77)+1 by omega]
  rw [z,List.replicate_succ,List.cons_append]
  exact ⟨_,rfl⟩

end
end ArticleHalt
#print axioms ArticleHalt.stop
#print axioms ArticleHalt.atEnd
#print axioms ArticleHalt.suffix
