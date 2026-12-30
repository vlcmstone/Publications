import ArticleLane

namespace ArticleSeek
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleCoords ArticleDisplace ArticleSquare ArticleLane
open ArticleProducer ArticleDispatchEntry
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
noncomputable section

def backQ (b : Bool) : Label := if b then 332 else 113
def locateQ (b : Bool) : Label := if b then 183 else 253
def slotQ (b : Bool) : Label := if b then 387 else 285

variable (c h t p j v : Ray)
theorem stride (i : Nat) (e : h i=false) :
    Trip (grid c h t off p j v) 96 (8*i+2) (grid c h t off p j v) 96 (8*(i+1)+2) := by
  refine sameTo (d:=false) (k:=7) (m:=34) (by intro z; cases z) (by change 8*i+2+8 = _; omega) ?_ ?_
  · rw [lane2,e]
    decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun _ => by change (grid c h t off p j v) (8*i+2+2)=false; rw [show 8*i+2+2=8*i+4 by omega,lane4]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid c h t off p j v) (8*i+2+6)=false; rw [show 8*i+2+6=8*(i+1) by omega,lane0]; simp [hot]),
      (fun h => nomatch h),trivial⟩

theorem sense (i : Nat) (e : h i=true) :
    Trip (grid c h t off p j v) 96 (8*i+2) (grid c h t off p j v) 279 (8*i+3) := by
  refine sameTo (d:=false) (k:=0) (m:=0) (by intro z; cases z) (by change 8*i+2+1 = _; omega) ?_ ?_
  · rw [lane2,e]
    decide +kernel
  · exact trivial

theorem get (i : Nat) (b : Bool) (e : t i=b) :
    Trip (grid c h t off p j v) 279 (8*i+3) (grid c h t off p j v) (backQ b) (8*i) := by
  refine sameTo (d:=true) (k:=2) (m:=0) (by intro;omega) (by change 8*i+3-3 = _; omega) ?_ ?_
  · rw [lane3,e]
    cases b <;> decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun h => nomatch h),trivial⟩

theorem retreat (i : Nat) (b : Bool) :
    Trip (grid c h t off p j v) (backQ b) (8*(i+1)) (grid c h t off p j v) (backQ b) (8*i) := by
  refine sameTo (d:=true) (k:=7) (m:=8) (by intro;omega) (by change 8*(i+1)-8 = _; omega) ?_ ?_
  · rw [lane0,behind]
    cases b <;> decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid c h t off p j v) (8*(i+1)-1-1-1-1)=false; rw [show 8*(i+1)-1-1-1-1=8*((i+1)-1)+4 by omega,lane4]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),trivial⟩

theorem base (b : Bool) :
    Trip (grid c h t off p j v) (backQ b) (8*0) (grid c h t off p j v) (locateQ b) (8*0+1) := by
  refine sameTo (d:=false) (k:=0) (m:=0) (by intro z; cases z) (by change 8*0+1 = _; omega) ?_ ?_
  · rw [lane0,hit]
    cases b <;> decide +kernel
  · exact trivial

theorem forward (i : Nat) (b : Bool) (e : c i=false) :
    Trip (grid c h t off p j v) (locateQ b) (8*i+1) (grid c h t off p j v) (locateQ b) (8*(i+1)+1) := by
  refine sameTo (d:=false) (k:=7) (m:=68) (by intro z; cases z) (by change 8*i+1+8 = _; omega) ?_ ?_
  · rw [lane1,e]
    cases b <;> decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid c h t off p j v) (8*i+1+3)=false; rw [show 8*i+1+3=8*i+4 by omega,lane4]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid c h t off p j v) (8*i+1+7)=false; rw [show 8*i+1+7=8*(i+1) by omega,lane0]; simp [hot]),trivial⟩

theorem found (i : Nat) (b : Bool) (e : c i=true) (d : put c i false=off) :
    Trip (grid c h t off p j v) (locateQ b) (8*i+1) (grid off h t off p j v) (slotQ b) (8*i+5) := by
  refine jumpTo (b:=false) (d:=false) (k:=3) (m:=4) (by intro z; cases z) (by change 8*i+1+4 = _; omega) ?_ ?_ ?_
  · rw [lane1,e]
    cases b <;> decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid c h t off p j v) (8*i+1+3)=false; rw [show 8*i+1+3=8*i+4 by omega,lane4]; rfl),trivial⟩
  · rw [punch1,d]


theorem seek (i k : Nat) (b : Bool) (e : t i=b) :
    Trip (grid (hot k) (hot i) t off p j v) 96 2
      (grid off (hot i) t off p j v) (slotQ b) (8*k+5) := by
  let f := grid (hot k) (hot i) t off p j v
  refine (upwards f 96 2 i (fun x z => stride _ _ _ _ _ _ x (miss z))).trans ?_
  refine (sense _ _ _ _ _ _ i (hit i)).trans ?_
  refine (get _ _ _ _ _ _ i b e).trans ?_
  refine (downwards f (backQ b) i (fun x => retreat _ _ _ _ _ _ x b)).trans ?_
  refine (base _ _ _ _ _ _ b).trans ?_
  refine (upwards f (locateQ b) 1 k (fun x z => forward _ _ _ _ _ _ x b (miss z))).trans ?_
  exact found _ _ _ _ _ _ k b (hit k) (clearHot k)

end
end ArticleSeek
#print axioms ArticleSeek.seek
