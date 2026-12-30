import ArticleHome
import ArticleBits

namespace ArticleEvent
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleCoords ArticleDisplace ArticleSquare ArticleLane
open ArticleProducer ArticleDispatchEntry
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192
noncomputable section


def cursorQ (b : Bool) : Label := if b then 498 else 217
def rewindQ : Option Bool → Label
  | none => 191
  | some false => 100
  | some true => 233

variable (c h t p j v : Ray)
theorem toC :
    Trip (grid c h t off p j v) 86 (8*0) (grid c h t off p j v) 90 (8*0+1) := by
  refine sameTo (d:=false) (k:=0) (m:=0) (by intro z; cases z) (by change 8*0+1 = _; omega) ?_ ?_
  · rw [lane0,hit]
    decide +kernel
  · exact trivial

theorem find (i : Nat) (e : c i=false) :
    Trip (grid c h t off p j v) 90 (8*i+1) (grid c h t off p j v) 90 (8*(i+1)+1) := by
  refine sameTo (d:=false) (k:=7) (m:=68) (by intro z; cases z) (by change 8*i+1+8 = _; omega) ?_ ?_
  · rw [lane1,e]
    decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid c h t off p j v) (8*i+1+3)=false; rw [show 8*i+1+3=8*i+4 by omega,lane4]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid c h t off p j v) (8*i+1+7)=false; rw [show 8*i+1+7=8*(i+1) by omega,lane0]; simp [hot]),trivial⟩

theorem erase (i : Nat) :
    Trip (grid (hot i) h t off p j v) 90 (8*i+1) (grid off h t off p j v) 300 (8*i+5) := by
  refine jumpTo (b:=false) (d:=false) (k:=3) (m:=4) (by intro z; cases z) (by change 8*i+1+4 = _; omega) ?_ ?_ ?_
  · rw [lane1,hit]
    decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid (hot i) h t off p j v) (8*i+1+3)=false; rw [show 8*i+1+3=8*i+4 by omega,lane4]; rfl),trivial⟩
  · rw [punch1,clearHot]

theorem quiet (i : Nat) (e : p i=false) :
    Trip (grid off h t off p j v) 300 (8*i+5) (grid off h t off p j v) 394 (8*(i+2)+4) := by
  refine sameTo (d:=false) (k:=14) (m:=3148) (by intro z; cases z) (by change 8*i+5+15 = _; omega) ?_ ?_
  · rw [lane5,e]
    decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t off p j v) (8*i+5+3)=false; rw [show 8*i+5+3=8*(i+1) by omega,lane0]; simp [hot]),
      (fun _ => by change (grid off h t off p j v) (8*i+5+4)=false; rw [show 8*i+5+4=8*(i+1)+1 by omega,lane1]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t off p j v) (8*i+5+7)=false; rw [show 8*i+5+7=8*(i+1)+4 by omega,lane4]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t off p j v) (8*i+5+11)=false; rw [show 8*i+5+11=8*(i+2) by omega,lane0]; simp [hot]),
      (fun _ => by change (grid off h t off p j v) (8*i+5+12)=false; rw [show 8*i+5+12=8*(i+2)+1 by omega,lane1]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),trivial⟩

theorem out (i : Nat) (e : p i=true) :
    Trip (grid off h t off p j v) 300 (8*i+5) (grid off h t off p j v) 324 (8*(i+1)+5) := by
  refine sameTo (d:=false) (k:=7) (m:=76) (by intro z; cases z) (by change 8*i+5+8 = _; omega) ?_ ?_
  · rw [lane5,e]
    decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t off p j v) (8*i+5+3)=false; rw [show 8*i+5+3=8*(i+1) by omega,lane0]; simp [hot]),
      (fun _ => by change (grid off h t off p j v) (8*i+5+4)=false; rw [show 8*i+5+4=8*(i+1)+1 by omega,lane1]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t off p j v) (8*i+5+7)=false; rw [show 8*i+5+7=8*(i+1)+4 by omega,lane4]; rfl),trivial⟩

theorem digit (i : Nat) (b : Bool) (e : p i=b) :
    Trip (grid off h t off p j v) 324 (8*i+5) (grid off h t off p j v) (cursorQ b) (8*(i+1)+4) := by
  refine sameTo (d:=false) (k:=6) (m:=12) (by intro z; cases z) (by change 8*i+5+7 = _; omega) ?_ ?_
  · rw [lane5,e]
    cases b <;> decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t off p j v) (8*i+5+3)=false; rw [show 8*i+5+3=8*(i+1) by omega,lane0]; simp [hot]),
      (fun _ => by change (grid off h t off p j v) (8*i+5+4)=false; rw [show 8*i+5+4=8*(i+1)+1 by omega,lane1]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),trivial⟩

theorem flagN (i : Nat) :
    Trip (grid off h t off p j v) 394 (8*i+4) (grid off h t (hot i) p j v) 191 (8*i) := by
  refine jumpTo (b:=true) (d:=true) (k:=3) (m:=0) (by intro;omega) (by change 8*i+4-4 = _; omega) ?_ ?_ ?_
  · rw [lane4,show off i=false by rfl]
    decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),trivial⟩
  · rw [punch4,setHot]

theorem flagB (i : Nat) (b : Bool) :
    Trip (grid off h t off p j v) (cursorQ b) (8*i+4) (grid off h t (hot i) p j v) (rewindQ (some b)) (8*i) := by
  refine jumpTo (b:=true) (d:=true) (k:=3) (m:=0) (by intro;omega) (by change 8*i+4-4 = _; omega) ?_ ?_ ?_
  · rw [lane4,show off i=false by rfl]
    cases b <;> decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),trivial⟩
  · rw [punch4,setHot]

theorem prepare (i k : Nat) (o : Option Bool)
    (e : p k=o.isSome) (b : p (k+1)=o.getD false) :
    Trip (grid (hot k) h t off p j v) 86 (8*i)
      (grid off h t (hot (k+2)) p j v) (rewindQ o) 0 := by
  refine (ArticleHome.emptyU _ _ _ _ _ _ 86 i (by decide +kernel)).trans ?_
  refine (toC _ _ _ _ _ _).trans ?_
  refine (upwards _ 90 1 k (fun x z => find _ _ _ _ _ _ x (miss z))).trans ?_
  refine (erase _ _ _ _ _ k).trans ?_
  refine Trip.trans ?_ (ArticleHome.emptyC h t (hot (k+2)) p j v (rewindQ o) (k+2)
    (by rcases o with _|(_|_) <;> decide +kernel))
  cases o with
  | none => exact (quiet _ _ _ _ _ k e).trans (flagN _ _ _ _ _ (k+2))
  | some a =>
    refine (out _ _ _ _ _ k e).trans ?_
    exact (digit _ _ _ _ _ (k+1) a b).trans (flagB _ _ _ _ _ (k+2) a)

end
end ArticleEvent
#print axioms ArticleEvent.prepare
