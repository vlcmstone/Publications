import ArticlePair
import ArticleLoading
/- Follow the payload cursor through an arbitrary sequence of pairs.
   It is convenient to store completed columns in their outward order
   and to use their literal reversal on the way back. -/
namespace ArticleInput
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleBoot ArticleColumns
open ArticleCounter ArticleTracks ArticlePair
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
noncomputable section

def region (xs : List PairBits) (l : Word) := grid xs ++ false::true::l
def trail (xs : List PairBits) (r : Word) := (grid xs).reverse ++ true::r
def pending (xs : List PairBits) (l : Word) (i : Nat) (u : Word) :=
  ArticleStream.channel 8 (region xs l) i u

theorem reach (b : Bool) (xs : List PairBits) (l r : Word) :
    Walk (position (ArticleStream.payload b) (region xs l) (true::r))
      (2+8*xs.length) (hand (seekH b) (true::l) (trail xs r)) := by
  have a : Walk (position (ArticleStream.payload b) (region xs l) (true::r))
      2 (ArticleTracks.over (seekH b) xs (true::l) (true::r)) := by
    have e : ArticleTable.check
        ⟨(ArticleStream.payload b).val,1,1,0,2,0,(seekH b).val⟩=true := by
      cases b <;> decide +kernel
    cases xs <;> exact ArticleMotion.checked _ (seekH b) true false 1 0 e
      (by simp [ArticleWalk.allowed])
  have ok : seekH b=404 ∨ seekH b=455 ∨ seekH b=599 := by
    cases b
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  exact concat a (ArticleTracks.seek _ ok xs (true::l) (true::r))

theorem reversePair (xs : List PairBits) (v r : Word) (b : Bool) :
    (grid (saved v b)).reverse ++ trail xs r = trail (xs ++ saved v b) r := by
  simp [trail,grid,List.reverse_append,List.append_assoc]

theorem restart (xs : List PairBits) (l r : Word) :
    Walk (position 303 (false::true::l) (trail xs r)) (8*xs.length+1)
      (position 8 (true::region xs l) r) := by
  refine concat (ArticleTracks.back 303 (Or.inl rfl) xs (false::true::l) (true::r)) ?_
  exact single 8 true true
    (show ArticleTable.slotMatches 303 1 1 1 8=true from by decide +kernel) (.done _)

theorem loadPair (xs : List PairBits) (v l : Word) (ok : Valid v l)
    (b : Bool) (i : Nat) (u : Word) :
    Valid v.tail.tail (l.drop 16) ∧
    Walk (pending xs l i (b::u)) (2*i+16*xs.length+88)
      (pending (xs++saved v b) (l.drop 16) (i+26) u) := by
  let r := z (i+26) ++ ArticleLength.data u
  have a := ArticleStream.input b (region xs l) i u
  have g := concat a (reach b xs l r)
  obtain ⟨f,w⟩ := ArticlePair.write b v l (trail xs r) ok
  rw [reversePair] at w
  have y := concat (concat g w) (restart (xs++saved v b) (l.drop 16) r)
  rw [List.length_append,show (saved v b).length=2 by rfl,
    show 2*i+51+(2+8*xs.length)+18+(8*(xs.length+2)+1)=
      2*i+16*xs.length+88 by omega] at y
  exact ⟨f,y⟩

theorem findVacant (xs : List PairBits) (l r : Word) :
    Walk (position 11 (region xs l) (true::r)) (2+8*xs.length)
      (hand 404 (true::l) (trail xs r)) := by
  have a : Walk (position 11 (region xs l) (true::r))
      2 (ArticleTracks.over 404 xs (true::l) (true::r)) := by
    cases xs <;> exact ArticleMotion.checked _ 404 true false 1 0
      (show ArticleTable.check ⟨11,1,1,0,2,0,404⟩=true from by decide +kernel)
      (by simp [ArticleWalk.allowed])
  exact concat a (ArticleTracks.seek 404 (Or.inl rfl) xs (true::l) (true::r))

theorem erase (l r : Word) :
    Walk (hand 404 (true::l) r) 2 (position 412 (false::false::l) r) := by
  exact ArticleMotion.checked _ 412 false true 1 1
    (show ArticleTable.check ⟨404,1,0,1,2,2,412⟩=true from by decide +kernel)
    (by exact ⟨fun _ => rfl,trivial⟩)

theorem origin (l r : Word) :
    Walk (position 412 (false::false::l) (true::r)) 6
      (position 96 l (true::true::true::r)) := by
  refine single 665 true false (show ArticleTable.slotMatches 412 1 1 0 665=true from by decide +kernel) ?_
  refine single 611 true false (show ArticleTable.slotMatches 665 0 1 0 611=true from by decide +kernel) ?_
  refine ArticleMotion.suffix (n:=2) _ 56 true true 1 0
    (show ArticleTable.check ⟨611,0,1,1,2,0,56⟩=true from by decide +kernel)
    (by simp [ArticleWalk.allowed]) ?_
  exact ArticleMotion.checked _ 96 true false 1 0
    (show ArticleTable.check ⟨56,1,1,0,2,0,96⟩=true from by decide +kernel)
    (by simp [ArticleWalk.allowed])

def loaded (xs : List PairBits) (l : Word) (i : Nat) :=
  position 96 ((grid xs ++ false::false::l).drop 2)
    (true::true::true::(z (i+19) ++ [true,true]))

theorem finish (xs : List PairBits) (l : Word) (i : Nat) :
    Walk (pending xs l i []) (2*i+16*xs.length+47) (loaded xs l i) := by
  let r := z (i+19) ++ [true,true]
  have u := concat (ArticleStream.ending (region xs l) i) (findVacant xs l r)
  have f := concat (concat u (erase l (trail xs r)))
    (ArticleTracks.back 412 (Or.inr rfl) xs (false::false::l) (true::r))
  have a : Walk (position 412 (grid xs ++ false::false::l) (true::r)) 6 (loaded xs l i) := by
    cases xs with
    | nil => exact origin l r
    | cons j ys => exact origin ((grid (j::ys) ++ false::false::l).drop 2) r
  have p := concat f a
  rw [show 2*i+37+(2+8*xs.length)+2+8*xs.length+6=2*i+16*xs.length+47 by omega] at p
  exact p
end
end ArticleInput
#print axioms ArticleInput.reach
#print axioms ArticleInput.loadPair
#print axioms ArticleInput.finish
