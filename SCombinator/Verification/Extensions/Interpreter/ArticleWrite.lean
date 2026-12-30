import ArticleHome

namespace ArticleWrite
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleCoords ArticleDisplace ArticleSquare ArticleLane
open ArticleProducer ArticleDispatchEntry
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
noncomputable section


def two (x y z w : Label) (b d : Bool) : Label :=
  if b then if d then w else z else if d then y else x
def dirQ (b : Bool) : Label := if b then 313 else 631
def resumeQ := two 624 684 565 270
def homeQ := two 341 351 249 122
def placeQ := two 689 456 454 121
def putQ := two 558 707 526 315
def originQ (d : Bool) : Label := if d then 319 else 500
def step (i : Nat) (d : Bool) := if d then i+1 else i-1

variable (c h t p j v : Ray)
theorem tag (i : Nat) (e : p i=true) :
    Trip (grid off h t off p j v) 285 (8*i+5) (grid off h t off p j v) 297 (8*(i+1)+5) := by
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

theorem writeBit (i : Nat) (b : Bool) (e : p i=b) :
    Trip (grid off h t off p j v) 297 (8*i+5) (grid off h t off p j v) (dirQ b) (8*(i+1)+5) := by
  refine sameTo (d:=false) (k:=7) (m:=76) (by intro z; cases z) (by change 8*i+5+8 = _; omega) ?_ ?_
  · rw [lane5,e]
    cases b <;> decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t off p j v) (8*i+5+3)=false; rw [show 8*i+5+3=8*(i+1) by omega,lane0]; simp [hot]),
      (fun _ => by change (grid off h t off p j v) (8*i+5+4)=false; rw [show 8*i+5+4=8*(i+1)+1 by omega,lane1]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t off p j v) (8*i+5+7)=false; rw [show 8*i+5+7=8*(i+1)+4 by omega,lane4]; rfl),trivial⟩

theorem direction (i : Nat) (b d : Bool) (e : p i=d) :
    Trip (grid off h t off p j v) (dirQ b) (8*i+5) (grid off h t off p j v) (resumeQ b d) (8*(i+1)+1) := by
  refine sameTo (d:=false) (k:=3) (m:=4) (by intro z; cases z) (by change 8*i+5+4 = _; omega) ?_ ?_
  · rw [lane5,e]
    cases b <;> cases d <;> decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t off p j v) (8*i+5+3)=false; rw [show 8*i+5+3=8*(i+1) by omega,lane0]; simp [hot]),trivial⟩

theorem resume (i : Nat) (b d : Bool) :
    Trip (grid off h t off p j v) (resumeQ b d) (8*i+1) (grid (hot i) h t off p j v) (homeQ b d) (8*i) := by
  refine jumpTo (b:=true) (d:=true) (k:=0) (m:=0) (by intro;omega) (by change 8*i+1-1 = _; omega) ?_ ?_ ?_
  · rw [lane1,show off i=false by rfl]
    cases b <;> cases d <;> decide +kernel
  · exact trivial
  · rw [punch1,setHot]

theorem start (b d : Bool) :
    Trip (grid c h t off p j v) (homeQ b d) (8*0) (grid c h t off p j v) (placeQ b d) (8*0+2) := by
  refine sameTo (d:=false) (k:=1) (m:=0) (by intro z; cases z) (by change 8*0+2 = _; omega) ?_ ?_
  · rw [lane0,hit]
    cases b <;> cases d <;> decide +kernel
  · exact ⟨(fun h => nomatch h),trivial⟩

theorem stride (i : Nat) (b d : Bool) (e : h i=false) :
    Trip (grid c h t off p j v) (placeQ b d) (8*i+2) (grid c h t off p j v) (placeQ b d) (8*(i+1)+2) := by
  refine sameTo (d:=false) (k:=7) (m:=34) (by intro z; cases z) (by change 8*i+2+8 = _; omega) ?_ ?_
  · rw [lane2,e]
    cases b <;> cases d <;> decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun _ => by change (grid c h t off p j v) (8*i+2+2)=false; rw [show 8*i+2+2=8*i+4 by omega,lane4]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid c h t off p j v) (8*i+2+6)=false; rw [show 8*i+2+6=8*(i+1) by omega,lane0]; simp [hot]),
      (fun h => nomatch h),trivial⟩

theorem release (i : Nat) (b d : Bool) :
    Trip (grid c (hot i) t off p j v) (placeQ b d) (8*i+2) (grid c off t off p j v) (putQ b d) (8*i+3) := by
  refine jumpTo (b:=false) (d:=false) (k:=0) (m:=0) (by intro z; cases z) (by change 8*i+2+1 = _; omega) ?_ ?_ ?_
  · rw [lane2,hit]
    cases b <;> cases d <;> decide +kernel
  · exact trivial
  · rw [punch2,clearHot]

theorem assign (i : Nat) (b d : Bool) :
    Trip (grid c off t off p j v) (putQ b d) (8*i+3) (grid c off (put t i b) off p j v) (originQ d) (8*i) := by
  refine jumpTo (b:=b) (d:=true) (k:=2) (m:=1) (by intro;omega) (by change 8*i+3-3 = _; omega) ?_ ?_ ?_
  · rw [lane3]
    cases t i <;> cases b <;> cases d <;> decide +kernel
  · exact ⟨(fun _ => by change (grid c off t off p j v) (8*i+3-1)=false; rw [show 8*i+3-1=8*i+2 by omega,lane2]; rfl),
      (fun h => nomatch h),trivial⟩
  · rw [punch3]

theorem right (i : Nat) :
    Trip (grid c off t off p j v) 319 (8*i) (grid c off t off p j v) 127 (8*(i+1)+2) := by
  refine sameTo (d:=false) (k:=9) (m:=138) (by intro z; cases z) (by change 8*i+10 = _; omega) ?_ ?_
  · rw [lane0]
    cases hot 0 i <;> decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun _ => by change (grid c off t off p j v) (8*i+2)=false; rw [show 8*i+2=8*i+2 by omega,lane2]; rfl),
      (fun h => nomatch h),
      (fun _ => by change (grid c off t off p j v) (8*i+4)=false; rw [show 8*i+4=8*i+4 by omega,lane4]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid c off t off p j v) (8*i+8)=false; rw [show 8*i+8=8*(i+1) by omega,lane0]; simp [hot]),
      (fun h => nomatch h),trivial⟩

theorem stay :
    Trip (grid c off t off p j v) 500 (8*0) (grid c off t off p j v) 127 (8*0+2) := by
  refine sameTo (d:=false) (k:=1) (m:=0) (by intro z; cases z) (by change 8*0+2 = _; omega) ?_ ?_
  · rw [lane0,hit]
    decide +kernel
  · exact ⟨(fun h => nomatch h),trivial⟩

theorem left (i : Nat) :
    Trip (grid c off t off p j v) 500 (8*(i+1)) (grid c off t off p j v) 127 (8*i+2) := by
  refine sameTo (d:=true) (k:=5) (m:=8) (by intro;omega) (by change 8*(i+1)-6 = _; omega) ?_ ?_
  · rw [lane0,behind]
    decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid c off t off p j v) (8*(i+1)-1-1-1-1)=false; rw [show 8*(i+1)-1-1-1-1=8*((i+1)-1)+4 by omega,lane4]; rfl),
      (fun h => nomatch h),trivial⟩

theorem mark (i : Nat) :
    Trip (grid c off t off p j v) 127 (8*i+2) (grid c (hot i) t off p j v) 86 (8*i) := by
  refine jumpTo (b:=true) (d:=true) (k:=1) (m:=0) (by intro;omega) (by change 8*i+2-2 = _; omega) ?_ ?_ ?_
  · rw [lane2,show off i=false by rfl]
    decide +kernel
  · exact ⟨(fun h => nomatch h),trivial⟩
  · rw [punch2,setHot]

theorem move (i : Nat) (d : Bool) :
    Trip (grid c off t off p j v) (originQ d) (8*i)
      (grid c (hot (step i d)) t off p j v) 86 (8*step i d) := by
  refine Trip.trans ?_ (mark c t p j v (step i d))
  cases d
  · cases i with
    | zero => exact stay c t p j v
    | succ i => exact left c t p j v i
  · exact right c t p j v i

theorem perform (i k : Nat) (b d : Bool)
    (a : p k=true) (e : p (k+1)=b) (l : p (k+2)=d) :
    Trip (grid off (hot i) t off p j v) 285 (8*k+5)
      (grid (hot (k+3)) (hot (step i d)) (put t i b) off p j v) 86 (8*step i d) := by
  refine (tag _ _ _ _ _ k a).trans ?_
  refine (writeBit _ _ _ _ _ (k+1) b e).trans ?_
  refine (direction _ _ _ _ _ (k+2) b d l).trans ?_
  refine (resume _ _ _ _ _ (k+3) b d).trans ?_
  refine (ArticleHome.emptyU _ _ _ _ _ _ (homeQ b d) (k+3)
    (by cases b <;> cases d <;> decide +kernel)).trans ?_
  refine (start _ _ _ _ _ _ b d).trans ?_
  refine (upwards _ (placeQ b d) 2 i
    (fun x z => stride _ _ _ _ _ _ x b d (miss z))).trans ?_
  refine (release _ _ _ _ _ i b d).trans ?_
  refine (assign _ _ _ _ _ i b d).trans ?_
  exact move _ _ _ _ _ i d

end
end ArticleWrite
#print axioms ArticleWrite.move
#print axioms ArticleWrite.perform
