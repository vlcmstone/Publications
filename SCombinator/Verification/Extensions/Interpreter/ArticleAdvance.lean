import ArticleBypass
import ArticleUnary

namespace ArticleAdvance
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleCoords ArticleDisplace ArticleSquare ArticleLane
open ArticleProducer ArticleDispatchEntry
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192
noncomputable section

open ArticleBits ArticleBypass

variable (h t u p j v : Ray)
theorem stride (c : Ray) (i : Nat) (e : c i=false) :
    Trip (grid c h t u p j v) 501 (8*i+1) (grid c h t u p j v) 501 (8*(i+1)+1) := by
  refine sameTo (d:=false) (k:=7) (m:=64) (by intro z; cases z) (by change 8*i+1+8 = _; omega) ?_ ?_
  · rw [lane1,e]
    decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid c h t u p j v) (8*i+1+7)=false; rw [show 8*i+1+7=8*(i+1) by omega,lane0]; simp [hot]),trivial⟩

theorem enter (i : Nat) :
    Trip (grid (hot i) h t u p j v) 501 (8*i+1) (grid off h t u p j v) 497 (8*i+5) := by
  refine jumpTo (b:=false) (d:=false) (k:=3) (m:=0) (by intro z; cases z) (by change 8*i+1+4 = _; omega) ?_ ?_ ?_
  · rw [lane1,hit]
    decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),trivial⟩
  · rw [punch1,clearHot]

theorem backFromP (i : Nat) :
    Trip (grid off h t u p j v) 477 (8*i+5) (grid off h t u p j v) 392 (8*i+1) := by
  refine sameTo (d:=true) (k:=3) (m:=0) (by intro;omega) (by change 8*i+5-4 = _; omega) ?_ ?_
  · rw [lane5]
    cases p i <;> decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),trivial⟩

theorem setC (i : Nat) :
    Trip (grid off h t u p j v) 392 (8*i+1) (grid (hot i) h t u p j v) 149 (8*i) := by
  refine jumpTo (b:=true) (d:=true) (k:=0) (m:=0) (by intro;omega) (by change 8*i+1-1 = _; omega) ?_ ?_ ?_
  · rw [lane1,show off i=false from rfl]
    decide +kernel
  · exact trivial
  · rw [punch1,setHot]

theorem toU (k : Nat) :
    Trip (grid (hot k) h t u p j v) 149 (8*0) (grid (hot k) h t u p j v) 55 (8*0+4) := by
  refine sameTo (d:=false) (k:=3) (m:=0) (by intro z; cases z) (by change 8*0+4 = _; omega) ?_ ?_
  · rw [lane0,hit]
    decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),trivial⟩

theorem leave (i : Nat) :
    Trip (grid off h t u p j v) 477 (8*i+5)
      (grid (hot i) h t u p j v) 55 4 := by
  refine (backFromP _ _ _ _ _ _ i).trans ?_
  refine (setC _ _ _ _ _ _ i).trans ?_
  refine (ArticleHome.free _ _ _ _ _ _ _ 149 i (by decide +kernel)).trans ?_
  exact toU _ _ _ _ _ _ i

variable {n : Nat}
theorem advance (k : Nat) (a b : Option (Action n))
    (shape : Has p k (record a ++ record b)) :
    Trip (grid (hot k) h t u p j v) 501 1
      (grid (hot (k+(record a ++ record b).length)) h t u p j v) 55 4 := by
  refine (upwards _ 501 1 k (fun x z => stride _ _ _ _ _ _ _ x (miss z))).trans ?_
  refine (enter _ _ _ _ _ _ k).trans ?_
  refine ((countCert _ _ _ _ _ _ false).record a shape.split.1).trans ?_
  refine ((countCert _ _ _ _ _ _ true).record b shape.split.2).trans ?_
  rw [List.length_append,← Nat.add_assoc]
  exact leave _ _ _ _ _ _ _

end
end ArticleAdvance
#print axioms ArticleAdvance.leave
#print axioms ArticleAdvance.advance
