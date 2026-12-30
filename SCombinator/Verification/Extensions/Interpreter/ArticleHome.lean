import ArticleLane

namespace ArticleHome
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleCoords ArticleDisplace ArticleSquare ArticleLane
open ArticleProducer ArticleDispatchEntry
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
noncomputable section

variable (c h t u p j v : Ray)
theorem freeStep (q : Label) (i : Nat) (ok : ArticleTable.check ⟨q.val,0,0,1,8,0,q.val⟩=true) :
    Trip (grid c h t u p j v) q (8*(i+1)) (grid c h t u p j v) q (8*i) := by
  refine sameTo (d:=true) (k:=7) (m:=0) (by intro;omega) (by change 8*(i+1)-8 = _; omega) ?_ ?_
  · rw [lane0,behind]
    exact ok
  · exact ⟨(fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),trivial⟩

theorem free (q : Label) (n : Nat) (ok : ArticleTable.check ⟨q.val,0,0,1,8,0,q.val⟩=true) :
    Trip (grid c h t u p j v) q (8*n) (grid c h t u p j v) q 0 :=
  downwards _ _ _ (fun i => freeStep c h t u p j v q i ok)

theorem emptyUStep (q : Label) (i : Nat) (ok : ArticleTable.check ⟨q.val,0,0,1,8,16,q.val⟩=true) :
    Trip (grid c h t off p j v) q (8*(i+1)) (grid c h t off p j v) q (8*i) := by
  refine sameTo (d:=true) (k:=7) (m:=8) (by intro;omega) (by change 8*(i+1)-8 = _; omega) ?_ ?_
  · rw [lane0,behind]
    exact ok
  · exact ⟨(fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid c h t off p j v) (8*(i+1)-1-1-1-1)=false; rw [show 8*(i+1)-1-1-1-1=8*((i+1)-1)+4 by omega,lane4]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),trivial⟩

theorem emptyU (q : Label) (n : Nat) (ok : ArticleTable.check ⟨q.val,0,0,1,8,16,q.val⟩=true) :
    Trip (grid c h t off p j v) q (8*n) (grid c h t off p j v) q 0 :=
  downwards _ _ _ (fun i => emptyUStep c h t p j v q i ok)

theorem emptyCStep (q : Label) (i : Nat) (ok : ArticleTable.check ⟨q.val,0,0,1,8,128,q.val⟩=true) :
    Trip (grid off h t u p j v) q (8*(i+1)) (grid off h t u p j v) q (8*i) := by
  refine sameTo (d:=true) (k:=7) (m:=64) (by intro;omega) (by change 8*(i+1)-8 = _; omega) ?_ ?_
  · rw [lane0,behind]
    exact ok
  · exact ⟨(fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t u p j v) (8*(i+1)-1-1-1-1-1-1-1)=false; rw [show 8*(i+1)-1-1-1-1-1-1-1=8*((i+1)-1)+1 by omega,lane1]; rfl),trivial⟩

theorem emptyC (q : Label) (n : Nat) (ok : ArticleTable.check ⟨q.val,0,0,1,8,128,q.val⟩=true) :
    Trip (grid off h t u p j v) q (8*n) (grid off h t u p j v) q 0 :=
  downwards _ _ _ (fun i => emptyCStep h t u p j v q i ok)

end
end ArticleHome
#print axioms ArticleHome.free
#print axioms ArticleHome.emptyU
#print axioms ArticleHome.emptyC
