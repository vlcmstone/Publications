import ArticleTurn

namespace ArticleDrain
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleCoords ArticleDisplace ArticleSquare ArticleLane
open ArticleProducer ArticleDispatchEntry
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
noncomputable section

open ArticleCounter ArticleColumns ArticleBoot

open ArticlePath ArticleStroke ArticleSpace ArticleTurn

theorem frame (v : Word) :
    ReadoutH.frame (LinearBridge.literal v)=ArticleStroke.header++(encoded v++[false]) := by
  have eq (w : Word) : ReadoutH.frame w = pair w++[false] := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      rw [ReadoutH.frame,ih]
      rfl
  rw [eq]
  simp [LinearBridge.literal,ArticleStroke.header,encoded,pair,Input.raw]

theorem enclose (e : Bool) (v l r : Word) :
    ∃ y, Path (face (gap none) (true::false::((encoded v).reverse++e::false::l)) r) y ∧
      End y v := by
  let t := (e::false::l).drop ArticleStroke.header.length
  let z := encoded v++false::true::r
  have a := room none (v.flatMap LinearBridge.block) e l r
  have b := ArticleStroke.introWord e l z
  have p := a.trans ((walk b).trans (land t _))
  refine ⟨_,p,rfl,true::r,?_⟩
  rw [frame,List.append_assoc,List.append_assoc]
  rfl

theorem drain (u v : Word) (k : Nat) (e : Bool) (l r : Word) :
    ∃ y, Path (stage k u (false::((encoded v).reverse++e::false::l)) r) y ∧
      End y (u.reverse++v) := by
  induction u generalizing v k e l with
  | nil =>
    obtain ⟨y,h,d⟩ := enclose e v l (z (k+2)++r)
    exact ⟨_,(finishPop k _ r).trans h,d⟩
  | cons b u ih =>
    obtain ⟨t,h⟩ := ArticleTurn.prepend b e v l (z (k+8)++trail u r)
    obtain ⟨y,g,d⟩ := ih (b::v) (k+8) false t
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ⟨y,(pop k b u _ r).trans (h.trans g),d⟩

theorem close (w : Word) (e : Bool) (l r : Word) :
    ∃ y, Path (stage 6 w.reverse (false::e::false::l) r) y ∧ End y w := by
  have h := drain w.reverse [] 6 e l r
  rw [List.reverse_reverse,List.append_nil] at h
  exact h

end
end ArticleDrain
#print axioms ArticleDrain.frame
#print axioms ArticleDrain.drain
#print axioms ArticleDrain.close
