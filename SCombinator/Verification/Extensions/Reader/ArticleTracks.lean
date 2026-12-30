import ArticleColumns
/- Whole-column walks for a payload of unbounded length. A column
   contains independent tape and program bits. It has no count mark,
   output bit or cursor. The cursor is just after the interval. -/
namespace ArticleTracks
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleBoot ArticleColumns
open ArticleMotion
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
noncomputable section

abbrev PairBits := Bool × Bool
def row (x : PairBits) : Word :=
  [false,false,x.1,false,x.2,false,false,false]
def grid (v : List PairBits) := v.flatMap row
def hand (q : Fin 828) (l r : Word) := face q l (false::r)
def over (q : Fin 828) (v : List PairBits) (l r : Word) :=
  hand q ((grid v ++ false::l).tail) r

theorem oneway (q : Fin 828) (h : q=404 ∨ q=455 ∨ q=599)
    (x : PairBits) (l r : Word) :
    Walk (hand q ((row x).tail ++ false::l) r) 8
      (hand q l ((row x).reverse ++ r)) := by
  have v : ArticleTable.check ⟨q.val,0,0,0,8,244,q.val⟩=true := by
    rcases h with rfl|rfl|rfl <;> decide +kernel
  exact ArticleMotion.checked _ q false false 7 122 v
    (by exact ⟨(fun h => nomatch h),fun _ => rfl,(fun h => nomatch h),
      fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,trivial⟩)

theorem seek (q : Fin 828) (h : q=404 ∨ q=455 ∨ q=599)
    (v : List PairBits) (l r : Word) :
    Walk (over q v l r) (8*v.length) (hand q l ((grid v).reverse ++ r)) := by
  induction v generalizing r with
  | nil => exact .done _
  | cons j v ih =>
    rw [show grid (j::v) = row j ++ grid v by rfl,List.reverse_append,
      List.append_assoc,List.length_cons,show 8*(v.length+1)=8+8*v.length by omega]
    have x := ih ((row j).reverse ++ r)
    cases v with
    | nil => exact concat (oneway q h j l r) x
    | cons a t => exact concat (oneway q h j ((grid (a::t) ++ false::l).tail) r) x

theorem backOne (q : Fin 828) (h : q=303 ∨ q=412) (x : PairBits) (l r : Word) :
    Walk (position q l ((row x).reverse ++ r)) 8
      (position q (row x ++ l) r) := by
  rcases h with rfl|rfl
  · exact ArticleMotion.checked _ 303 false true 7 75
      (show ArticleTable.check ⟨303,0,0,1,8,150,303⟩=true from by decide +kernel)
      (by exact ⟨fun _ => rfl,fun _ => rfl,(fun h => nomatch h),fun _ => rfl,
        (fun h => nomatch h),(fun h => nomatch h),fun _ => rfl,trivial⟩)
  · exact ArticleMotion.checked _ 412 false true 7 107
      (show ArticleTable.check ⟨412,0,0,1,8,214,412⟩=true from by decide +kernel)
      (by exact ⟨fun _ => rfl,fun _ => rfl,(fun h => nomatch h),fun _ => rfl,
        (fun h => nomatch h),fun _ => rfl,fun _ => rfl,trivial⟩)

theorem back (q : Fin 828) (h : q=303 ∨ q=412) (v : List PairBits) (l r : Word) :
    Walk (position q l ((grid v).reverse ++ r)) (8*v.length)
      (position q (grid v ++ l) r) := by
  induction v generalizing r with
  | nil => exact .done _
  | cons j v ih =>
    rw [show grid (j::v) = row j ++ grid v by rfl,List.append_assoc,List.reverse_append,
      List.append_assoc,List.length_cons,show 8*(v.length+1)=8*v.length+8 by omega]
    exact concat (ih _) (backOne q h j _ r)
end
end ArticleTracks
#print axioms ArticleTracks.seek
#print axioms ArticleTracks.back
