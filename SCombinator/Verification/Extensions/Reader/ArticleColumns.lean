import ArticleMotion
import ArticleStream

/- Indexed program storage. A stored column is seen starting at C.
   Its last position is O of the next column. This choice makes the
   return journey a literal reversal, with no change in padding. -/
namespace ArticleColumns
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleBoot ArticleCounter ArticleLength
open ArticleMotion ArticleStream
open ArticlePhysical (machine)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
noncomputable section

def face (q : Fin 828) (l r : Word) : C := ⟨q,Tape.top l,l.tail,r⟩
def seekC (b : Bool) : Fin 828 := if b then 63 else 124
def writeP (b : Bool) : Fin 828 := if b then 312 else 354
def cell (b : Bool) : Word := [false,false,false,false,b,false,false,false]
def cols (v : Word) := v.flatMap cell

theorem seekOne (b j : Bool) (l r : Word) :
    Walk (face (seekC b) (cell j ++ l) r) 8
      (face (seekC b) l ((cell j).reverse ++ r)) := by
  cases b
  · cases j <;> exact ArticleMotion.checked _ 124 false false 7 103
      (show ArticleTable.check ⟨124,0,0,0,8,206,124⟩=true from by decide +kernel)
      (by exact ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,(fun h => nomatch h),(fun h => nomatch h),fun _ => rfl,fun _ => rfl,trivial⟩)
  · cases j <;> exact ArticleMotion.checked _ 63 false false 7 103
      (show ArticleTable.check ⟨63,0,0,0,8,206,63⟩=true from by decide +kernel)
      (by exact ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,(fun h => nomatch h),(fun h => nomatch h),fun _ => rfl,fun _ => rfl,trivial⟩)

theorem seekAll (b : Bool) (v l r : Word) :
    Walk (face (seekC b) (cols v ++ l) r) (8*v.length)
      (face (seekC b) l ((cols v).reverse ++ r)) := by
  induction v generalizing r with
  | nil => exact .done _
  | cons j v ih =>
    rw [show cols (j::v) = cell j ++ cols v by rfl,List.append_assoc,List.reverse_append,
      List.append_assoc,List.length_cons,show 8*(v.length+1)=8+8*v.length by omega]
    exact concat (seekOne b j _ r) (ih _)

theorem returnOne (q : Fin 828) (h : q=13 ∨ q=242) (b : Bool) (l r : Word) :
    Walk (position q l ((cell b).reverse ++ r)) 8
      (position q (cell b ++ l) r) := by
  rcases h with rfl|rfl
  · cases b <;> exact ArticleMotion.checked _ 13 false true 7 57 (show ArticleTable.check ⟨13,0,0,1,8,114,13⟩=true from by decide +kernel)
      (by exact ⟨fun _ => rfl,(fun h => nomatch h),(fun h => nomatch h),fun _ => rfl,fun _ => rfl,fun _ => rfl,(fun h => nomatch h),trivial⟩)
  · cases b <;> exact ArticleMotion.checked _ 242 false true 7 107 (show ArticleTable.check ⟨242,0,0,1,8,214,242⟩=true from by decide +kernel)
      (by exact ⟨fun _ => rfl,fun _ => rfl,(fun h => nomatch h),fun _ => rfl,(fun h => nomatch h),fun _ => rfl,fun _ => rfl,trivial⟩)

theorem returnAll (q : Fin 828) (h : q=13 ∨ q=242) (v l r : Word) :
    Walk (position q l ((cols v).reverse ++ r)) (8*v.length)
      (position q (cols v ++ l) r) := by
  induction v generalizing r with
  | nil => exact .done _
  | cons j v ih =>
    rw [show cols (j::v) = cell j ++ cols v by rfl,List.append_assoc,List.reverse_append,
      List.append_assoc,List.length_cons,show 8*(v.length+1)=8*v.length+8 by omega]
    exact concat (ih _) (returnOne q h j _ r)

def live (n : Nat) := true::z 4 ++ marks (n+1)
def startP (v : Word) (n i : Nat) (u : Word) :=
  ArticleStream.channel 1 (cols v ++ live n) i u

theorem first (v x : Word) (n : Nat) (e : v.length=n+1) :
    Walk (afterLength v x) 3 (startP [] n (26*v.length+59) (v++x)) := by
  unfold afterLength home startP
  rw [e]
  refine ArticleCounter.single 667 true false
    (show ArticleTable.slotMatches 16 1 1 0 667=true from by decide +kernel) ?_
  exact ArticleMotion.checked _ 1 true true 1 0 (show ArticleTable.check ⟨667,0,1,1,2,0,1⟩=true from by decide +kernel)
    (by simp [ArticleWalk.allowed])

theorem install (b : Bool) (n : Nat) (r : Word) :
    Walk (face (seekC b) (live n) r) 5
      (face 192 (marks (n+1)) (b::(z 4 ++ r))) := by
  cases b
  · refine ArticleMotion.suffix (n:=1) _ 354 false false 3 7
      (show ArticleTable.check ⟨124,1,0,0,4,14,354⟩=true from by decide +kernel) (by exact ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,trivial⟩) ?_
    exact ArticleCounter.single 192 false false
      (show ArticleTable.slotMatches 354 0 0 0 192=true from by decide +kernel) (.done _)
  · refine ArticleMotion.suffix (n:=1) _ 312 false false 3 7
      (show ArticleTable.check ⟨63,1,0,0,4,14,312⟩=true from by decide +kernel) (by exact ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,trivial⟩) ?_
    exact ArticleCounter.single 192 true false
      (show ArticleTable.slotMatches 312 0 1 0 192=true from by decide +kernel) (.done _)

end
end ArticleColumns
#print axioms ArticleColumns.seekAll
#print axioms ArticleColumns.returnAll
#print axioms ArticleColumns.first
#print axioms ArticleColumns.install
