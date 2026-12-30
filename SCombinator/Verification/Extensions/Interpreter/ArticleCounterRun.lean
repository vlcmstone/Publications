import ArticleAdvance

namespace ArticleCounterRun
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleCoords ArticleDisplace ArticleSquare ArticleLane
open ArticleProducer ArticleDispatchEntry
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
noncomputable section

open ArticleBits ArticleAdvance
variable {n : Nat} (P : Program n) (h t j v : Ray)

theorem origin : (address P 0).length=0 := by
  simp [address]

theorem distance (q r : Fin (n+1)) (e : r.val=q.val+1) :
    (address P r).length =
      (address P q).length+(record (P q false)++record (P q true)).length := by
  have b : q.val < (List.finRange (n+1)).length := by simp
  unfold address
  rw [e,List.take_succ_eq_append_getElem b,List.flatMap_append,List.length_append]
  simp

theorem pair (q : Fin (n+1)) :
    Has (ArticleSquare.bit (code P)) (address P q).length
      (record (P q false)++record (P q true)) := by
  obtain ⟨w,e⟩ := ArticleProjection.program P q
  rw [← List.append_assoc (record (P q false))] at e
  rw [e]
  exact (after _ _).split.1

def counting (q : Fin (n+1)) (i : Nat) :=
  grid (hot (address P q).length) h t (hot i) (ArticleSquare.bit (code P)) j v

def ready (q : Fin (n+1)) :=
  grid (hot (address P q).length) h t off (ArticleSquare.bit (code P)) j v

theorem count (d q : Fin (n+1)) (i m : Nat) (e : q.val+m=d.val)
    (seg : Has (ArticleSquare.bit (code P)) i (List.replicate m true ++ [false])) :
    Trip (counting P h t j v q i) 55 4 (ready P h t j v d) 96 2 := by
  induction m generalizing q i with
  | zero =>
    have eq : q=d := Fin.ext e
    subst q
    exact ArticleUnary.done _ _ _ _ _ _ i seg.head
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append] at seg
    let r : Fin (n+1) := ⟨q.val+1,by omega⟩
    have step : r.val=q.val+1 := rfl
    refine (ArticleUnary.tick _ _ _ _ _ _ i seg.head).trans ?_
    have a := ArticleAdvance.advance h t (hot (i+1)) (ArticleSquare.bit (code P)) j v
      (address P q).length (P q false) (P q true) (pair P q)
    rw [← distance P q r step] at a
    exact a.trans (ih r (i+1) (by omega) seg.rest)

theorem dispatch (d : Fin (n+1)) (i : Nat)
    (seg : Has (ArticleSquare.bit (code P)) i (List.replicate d.val true ++ [false])) :
    Trip (grid off h t (hot i) (ArticleSquare.bit (code P)) j v) 125 1
      (ready P h t j v d) 96 2 := by
  refine (ArticleUnary.init _ _ _ _ _ _).trans ?_
  have go := count P h t j v d 0 i d.val (by simp) seg
  unfold counting at go
  rw [origin] at go
  exact go

end
end ArticleCounterRun
#print axioms ArticleCounterRun.distance
#print axioms ArticleCounterRun.count
#print axioms ArticleCounterRun.dispatch
