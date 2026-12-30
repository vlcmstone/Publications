import ArticleStroke
import ArticlePath

namespace ArticleSpace
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleCoords ArticleDisplace ArticleSquare ArticleLane
open ArticleProducer ArticleDispatchEntry
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192
noncomputable section

open ArticleCounter ArticleColumns ArticleBoot

open ArticlePath ArticleStroke

def start : Option Bool → Label
  | none => 733
  | some b => first b

def pairBack (w : Word) := (pair w.reverse).reverse

theorem backward (b : Bool) (w : Word) : pairBack (b::w)=b::true::pairBack w := by
  simp [pairBack,pair,Input.raw]

theorem barrier (o : Option Bool) (b : Bool) (l r : Word) :
    Path (face (gap o) (true::false::b::l) r)
      (face (space o) l (b::false::true::r)) :=
  walk (ArticleMotion.checked _ (space o) true false 2 0
    (show ArticleTable.check ⟨(gap o).val,1,1,0,3,0,(space o).val⟩=true by
      rcases o with _|(_|_) <;> decide +kernel)
    ⟨(fun h => nomatch h),(fun h => nomatch h),trivial⟩)

theorem control (o : Option Bool) (b : Bool) (l r : Word) :
    Path (face (space o) (true::b::l) r)
      (face (space o) l (b::true::r)) :=
  walk (ArticleMotion.checked _ (space o) true false 1 0
    (show ArticleTable.check ⟨(space o).val,1,1,0,2,0,(space o).val⟩=true by
      rcases o with _|(_|_) <;> decide +kernel)
    ⟨(fun h => nomatch h),trivial⟩)

theorem stop (o : Option Bool) (e : Bool) (l r : Word) :
    Path (face (space o) (false::l) (e::r)) (face (start o) (e::false::l) r) := by
  refine Path.prepend (start o) false true
    (show ArticleTable.slotMatches (space o).val 0 0 1 (start o).val=true by
      rcases o with _|(_|_) <;> decide +kernel) ?_
  exact Path.refl _

theorem search (o : Option Bool) (w : Word) (b e : Bool) (l r : Word) :
    Path (face (space o) (true::(pairBack w++e::false::l)) (b::r))
      (face (start o) (e::false::l) (pair w.reverse++true::b::r)) := by
  induction w generalizing b r with
  | nil => exact (control o e (false::l) (b::r)).trans (stop o e l _)
  | cons a w ih =>
    rw [backward,List.cons_append,List.cons_append,List.reverse_cons]
    refine (control o a _ _).trans ?_
    have eq : pair (w.reverse++[a])=pair w.reverse++[true,a] := by simp [pair,Input.raw]
    rw [eq,List.append_assoc]
    exact ih a (true::b::r)

theorem room (o : Option Bool) (w : Word) (e : Bool) (l r : Word) :
    Path (face (gap o) (true::false::((pair w).reverse++e::false::l)) r)
      (face (start o) (e::false::l) (pair w++false::true::r)) := by
  suffices all : ∀ xs : Word, Path (face (gap o) (true::false::(pairBack xs++e::false::l)) r)
      (face (start o) (e::false::l) (pair xs.reverse++false::true::r)) by
    simpa only [pairBack,List.reverse_reverse] using all w.reverse
  intro xs
  cases xs with
  | nil => exact (barrier o e (false::l) r).trans (stop o e l _)
  | cons a xs =>
    rw [backward,List.cons_append,List.cons_append,List.reverse_cons]
    refine (barrier o a _ _).trans ?_
    have eq : pair (xs.reverse++[a])=pair xs.reverse++[true,a] := by simp [pair,Input.raw]
    rw [eq,List.append_assoc]
    exact search o xs a e l (false::true::r)

end
end ArticleSpace
#print axioms ArticleSpace.control
#print axioms ArticleSpace.room
