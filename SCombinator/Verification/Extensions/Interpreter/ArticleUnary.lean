import ArticleHome

namespace ArticleUnary
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleCoords ArticleDisplace ArticleSquare ArticleLane
open ArticleProducer ArticleDispatchEntry
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
noncomputable section


variable (c h t u p j v : Ray)
theorem init :
    Trip (grid off h t u p j v) 125 (8*0+1) (grid (hot 0) h t u p j v) 55 (8*0+4) := by
  refine jumpTo (b:=true) (d:=false) (k:=2) (m:=0) (by intro z; cases z) (by change 8*0+1+3 = _; omega) ?_ ?_ ?_
  · rw [lane1,show off 0=false from rfl]
    decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun h => nomatch h),trivial⟩
  · rw [punch1,setHot]

theorem find (i : Nat) (e : u i=false) :
    Trip (grid c h t u p j v) 55 (8*i+4) (grid c h t u p j v) 55 (8*(i+1)+4) := by
  refine sameTo (d:=false) (k:=7) (m:=8) (by intro z; cases z) (by change 8*i+4+8 = _; omega) ?_ ?_
  · rw [lane4,e]
    decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid c h t u p j v) (8*i+4+4)=false; rw [show 8*i+4+4=8*(i+1) by omega,lane0]; simp [hot]),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),trivial⟩

theorem found (i : Nat) :
    Trip (grid c h t (hot i) p j v) 55 (8*i+4) (grid c h t off p j v) 276 (8*i+5) := by
  refine jumpTo (b:=false) (d:=false) (k:=0) (m:=0) (by intro z; cases z) (by change 8*i+4+1 = _; omega) ?_ ?_ ?_
  · rw [lane4,hit]
    decide +kernel
  · exact trivial
  · rw [punch4,clearHot]

theorem stop (i : Nat) (e : p i=false) :
    Trip (grid c h t off p j v) 276 (8*i+5) (grid c h t off p j v) 56 (8*i) := by
  refine sameTo (d:=true) (k:=4) (m:=1) (by intro;omega) (by change 8*i+5-5 = _; omega) ?_ ?_
  · rw [lane5,e]
    decide +kernel
  · exact ⟨(fun _ => by change (grid c h t off p j v) (8*i+5-1)=false; rw [show 8*i+5-1=8*i+4 by omega,lane4]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),trivial⟩

theorem origin :
    Trip (grid c h t off p j v) 56 (8*0) (grid c h t off p j v) 96 (8*0+2) := by
  refine sameTo (d:=false) (k:=1) (m:=0) (by intro z; cases z) (by change 8*0+2 = _; omega) ?_ ?_
  · rw [lane0,hit]
    decide +kernel
  · exact ⟨(fun h => nomatch h),trivial⟩

theorem next (i : Nat) (e : p i=true) :
    Trip (grid c h t off p j v) 276 (8*i+5) (grid c h t off p j v) 393 (8*(i+1)+4) := by
  refine sameTo (d:=false) (k:=6) (m:=4) (by intro z; cases z) (by change 8*i+5+7 = _; omega) ?_ ?_
  · rw [lane5,e]
    decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid c h t off p j v) (8*i+5+3)=false; rw [show 8*i+5+3=8*(i+1) by omega,lane0]; simp [hot]),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),trivial⟩

theorem renew (i : Nat) :
    Trip (grid c h t off p j v) 393 (8*i+4) (grid c h t (hot i) p j v) 180 (8*i) := by
  refine jumpTo (b:=true) (d:=true) (k:=3) (m:=0) (by intro;omega) (by change 8*i+4-4 = _; omega) ?_ ?_ ?_
  · rw [lane4,show off i=false from rfl]
    decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),trivial⟩
  · rw [punch4,setHot]

theorem restart :
    Trip (grid c h t u p j v) 180 (8*0) (grid c h t u p j v) 501 (8*0+1) := by
  refine sameTo (d:=false) (k:=0) (m:=0) (by intro z; cases z) (by change 8*0+1 = _; omega) ?_ ?_
  · rw [lane0,hit]
    decide +kernel
  · exact trivial

theorem scan (i : Nat) :
    Trip (grid c h t (hot i) p j v) 55 4 (grid c h t off p j v) 276 (8*i+5) := by
  refine (upwards _ 55 4 i (fun x z => find _ _ _ _ _ _ _ x (miss z))).trans ?_
  exact found _ _ _ _ _ _ i

theorem done (i : Nat) (e : p i=false) :
    Trip (grid c h t (hot i) p j v) 55 4 (grid c h t off p j v) 96 2 := by
  refine (scan _ _ _ _ _ _ i).trans ?_
  refine (stop _ _ _ _ _ _ i e).trans ?_
  refine (ArticleHome.free _ _ _ _ _ _ _ 56 i (by decide +kernel)).trans ?_
  exact origin _ _ _ _ _ _

theorem tick (i : Nat) (e : p i=true) :
    Trip (grid c h t (hot i) p j v) 55 4 (grid c h t (hot (i+1)) p j v) 501 1 := by
  refine (scan _ _ _ _ _ _ i).trans ?_
  refine (next _ _ _ _ _ _ i e).trans ?_
  refine (renew _ _ _ _ _ _ (i+1)).trans ?_
  refine (ArticleHome.free _ _ _ _ _ _ _ 180 (i+1) (by decide +kernel)).trans ?_
  exact restart _ _ _ _ _ _ _

end
end ArticleUnary
#print axioms ArticleUnary.scan
#print axioms ArticleUnary.done
#print axioms ArticleUnary.tick
