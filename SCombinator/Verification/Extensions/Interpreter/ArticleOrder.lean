import ArticleSeek
import ArticleBypass

namespace ArticleOrder
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleCoords ArticleDisplace ArticleSquare ArticleLane
open ArticleProducer ArticleDispatchEntry
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
noncomputable section

open ArticleBits ArticleSeek ArticleBypass

variable {n : Nat}
def index (P : Program n) (s : State n) :=
  (address P s.q).length + (if s.a then (record (P s.q false)).length else 0)

def located (P : Program n) (s : State n) :=
  grid off (hot s.left.length) (ArticleSquare.bit (data s)) off (ArticleSquare.bit (code P))
    (resident s.log) (ArticleSquare.bit s.log)

theorem readAt (P : Program n) (s : State n) :
    Trip (image P s) 96 2 (located P s) 285 (8*index P s+5) ∧
    Has (ArticleSquare.bit (code P)) (index P s) (record (P s.q s.a)) := by
  obtain ⟨w,shape⟩ := ArticleProjection.program P s.q
  have seg : Has (ArticleSquare.bit (code P)) (address P s.q).length
      (record (P s.q false) ++ (record (P s.q true) ++ w)) := by
    rw [shape]
    exact after _ _
  have d : ArticleSquare.bit (data s) s.left.length=s.a := by
    simpa only [ArticleDispatchEntry.data,List.length_reverse] using hasBit s.left.reverse s.a s.right
  have z := ArticleSeek.seek (ArticleSquare.bit (data s)) (ArticleSquare.bit (code P))
    (resident s.log) (ArticleSquare.bit s.log) s.left.length (address P s.q).length s.a d
  rw [ArticleBits.view]
  unfold index located
  cases e : s.a with
  | false =>
    rw [e] at z
    exact ⟨z,seg.split.1⟩
  | true =>
    rw [e] at z
    have g := (readCert (hot s.left.length) (ArticleSquare.bit (data s))
      (ArticleSquare.bit (code P)) (resident s.log) (ArticleSquare.bit s.log)).record
        (P s.q false) seg.split.1
    exact ⟨z.trans g,seg.split.2.split.1⟩

theorem positive {f g : Ray} {i j : Nat} {q t : Label} {r : Word} {y : C}
    (a : Fits f r q i y) (trip : Trip f q i g t j) (ne : q≠t) :
    ∃ k z, Walk y (k+1) z ∧ Fits g r t j z := by
  obtain ⟨k,z,u,v⟩ := trip _ _ a
  cases k with
  | zero =>
    cases u
    exact False.elim (ne (a.state.symm.trans v.state))
  | succ k => exact ⟨k,z,u,v⟩

end
end ArticleOrder
#print axioms ArticleOrder.readAt
#print axioms ArticleOrder.positive
