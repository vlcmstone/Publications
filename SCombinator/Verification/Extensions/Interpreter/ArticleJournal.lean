import ArticleEvent
import ArticleShadow

namespace ArticleJournal
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleCoords ArticleDisplace ArticleSquare ArticleLane
open ArticleProducer ArticleDispatchEntry
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
noncomputable section

open ArticleBits ArticleEvent ArticleColumns

def enter (b : Bool) : Label := if b then 446 else 62
def emitQ (b : Bool) : Label := if b then 598 else 79
variable (h t u p j v : Ray)
theorem quiet :
    Trip (grid off h t u p j v) 191 (8*0) (grid off h t u p j v) 125 (8*0+1) := by
  refine sameTo (d:=false) (k:=0) (m:=0) (by intro z; cases z) (by change 8*0+1 = _; omega) ?_ ?_
  · rw [lane0,hit]
    decide +kernel
  · exact trivial

theorem logging (b : Bool) :
    Trip (grid off h t u p j v) (rewindQ (some b)) (8*0) (grid off h t u p j v) (enter b) (8*0+6) := by
  refine sameTo (d:=false) (k:=5) (m:=1) (by intro z; cases z) (by change 8*0+6 = _; omega) ?_ ?_
  · rw [lane0,hit]
    cases b <;> decide +kernel
  · exact ⟨(fun _ => by change (grid off h t u p j v) (8*0+1)=false; rw [show 8*0+1=8*0+1 by omega,lane1]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),trivial⟩

theorem stride (i : Nat) (b : Bool) (e : j i=true) :
    Trip (grid off h t u p j v) (enter b) (8*i+6) (grid off h t u p j v) (enter b) (8*(i+1)+6) := by
  refine sameTo (d:=false) (k:=7) (m:=6) (by intro z; cases z) (by change 8*i+6+8 = _; omega) ?_ ?_
  · rw [lane6,e]
    cases b <;> decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun _ => by change (grid off h t u p j v) (8*i+6+2)=false; rw [show 8*i+6+2=8*(i+1) by omega,lane0]; simp [hot]),
      (fun _ => by change (grid off h t u p j v) (8*i+6+3)=false; rw [show 8*i+6+3=8*(i+1)+1 by omega,lane1]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),trivial⟩

theorem useJ (i : Nat) (b : Bool) (e : j i=false) :
    Trip (grid off h t u p j v) (enter b) (8*i+6) (grid off h t u p (put j i true) v) (emitQ b) (8*i+7) := by
  refine jumpTo (b:=true) (d:=false) (k:=0) (m:=0) (by intro z; cases z) (by change 8*i+6+1 = _; omega) ?_ ?_ ?_
  · rw [lane6,e]
    cases b <;> decide +kernel
  · exact trivial
  · rw [punch6]

theorem useV (i : Nat) (b : Bool) (e : v i=false) :
    Trip (grid off h t u p j v) (emitQ b) (8*i+7) (grid off h t u p j (put v i b)) (ArticleShadow.home b) (8*i) := by
  refine jumpTo (b:=b) (d:=true) (k:=6) (m:=32) (by intro;omega) (by change 8*i+7-7 = _; omega) ?_ ?_ ?_
  · rw [lane7,e]
    cases b <;> decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t u p j v) (8*i+7-1-1-1-1-1-1)=false; rw [show 8*i+7-1-1-1-1-1-1=8*i+1 by omega,lane1]; rfl),trivial⟩
  · rw [punch7]

theorem res (w : Word) (k : Nat) : resident w k=decide (k<w.length) := by
  apply Bool.eq_iff_iff.mpr
  simp [resident,List.drop_eq_nil_iff]

theorem present (w : Word) (b : Bool) :
    put (resident w) w.length true=resident (w++[b]) := by
  funext k
  by_cases z : k=w.length
  · subst k; simp [put,res]
  · simp [put,res,z,show k<w.length+1 ↔ k<w.length by omega]

theorem pad (w : Word) : ArticleSquare.bit (w++[false])=ArticleSquare.bit w := by
  induction w with
  | nil => funext k; cases k <;> simp [ArticleSquare.bit,Tape.top]
  | cons b w ih =>
    funext k
    cases k with
    | zero => rfl
    | succ k => exact congrFun ih k

theorem grow (w : Word) (b : Bool) :
    put (ArticleSquare.bit w) w.length b=ArticleSquare.bit (w++[b]) := by
  have e := ArticleBits.assign w [] false b
  rw [pad] at e
  exact e

def area (h t u p : Ray) (w : Word) := grid off h t u p (resident w) (ArticleSquare.bit w)

theorem logBit (w : Word) (b : Bool) :
    Trip (area h t u p w) (rewindQ (some b)) 0
      (area h t u p (w++[b])) (ArticleShadow.home b) 0 := by
  unfold area
  refine (logging _ _ _ _ _ _ b).trans ?_
  refine (upwards _ (enter b) 6 w.length (fun x z =>
    stride _ _ _ _ _ _ x b (by rw [res]; exact decide_eq_true z))).trans ?_
  refine (useJ _ _ _ _ _ _ w.length b (by simp [res])).trans ?_
  refine (useV _ _ _ _ _ _ w.length b (ArticleBits.empty w)).trans ?_
  rw [present,grow]
  exact ArticleHome.emptyC _ _ _ _ _ _ (ArticleShadow.home b) w.length
    (by cases b <;> decide +kernel)

theorem beyond {f : Ray} {y : C} (w : Word) (a : Nat) (b : Bool)
    (e : f 0=true) (h : Fits f (shadow a w) (ArticleShadow.home b) 0 y) :
    ∃ k z, Walk y k z ∧ Fits f (shadow a (w++[b])) 125 1 z := by
  have same : face (ArticleShadow.home b) (true::y.left) (shadow a w)=y := by
    change Tape.Cfg.mk _ true y.left _=y
    have r : y.right=shadow a w := h.right
    rw [← h.state,← r,← e,← h.bit]
  have z := ArticleShadow.append a w y.left b
  rw [same] at z
  refine ⟨_,_,z,rfl,h.left 0,?_,?_⟩
  · intro j
    change Tape.top (y.left.tail.drop j)=_
    rw [← List.drop_one,List.drop_drop,h.left]
    congr 1; omega
  · change true::shadow _ _=f 0::shadow _ _
    rw [e]

theorem publish (w : Word) (a : Nat) (o : Option Bool) (y : C)
    (r : Fits (area h t u p w) (shadow a w) (rewindQ o) 0 y) :
    ∃ k z, Walk y k z ∧
      Fits (area h t u p (w++o.toList)) (shadow a (w++o.toList)) 125 1 z := by
  cases o with
  | none =>
    rw [show (none : Option Bool).toList=[] from rfl,List.append_nil]
    exact quiet h t u p _ _ _ y r
  | some b =>
    obtain ⟨_,_,m,z⟩ := logBit h t u p w b _ _ r
    obtain ⟨_,_,s,d⟩ := beyond w a b rfl z
    exact ⟨_,_,concat m s,d⟩

end
end ArticleJournal
#print axioms ArticleJournal.logBit
#print axioms ArticleJournal.beyond
#print axioms ArticleJournal.publish
