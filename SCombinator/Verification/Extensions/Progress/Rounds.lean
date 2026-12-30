import Activation
namespace Rounds
open Activation Robust Robust.Tree
local infixl:65 " ⬝ₛ " => Tree.ap
inductive Path : Tree → Tree → Prop where
 | refl (a) : Path a a
 | single {a b} : Step a b → Path a b
 | trans {a b c} : Path a b → Path b c → Path a c
variable {a b c d : Tree}
theorem left (p : Path a b) (x) : Path (a ⬝ₛ x) (b ⬝ₛ x) := by
  induction p with
  | refl => exact .refl _
  | single e => exact .single (.l _ e)
  | trans _ _ i j => exact .trans i j
theorem right (x) (p : Path a b) : Path (x ⬝ₛ a) (x ⬝ₛ b) := by
  induction p with
  | refl => exact .refl _
  | single e => exact .single (.r _ e)
  | trans _ _ i j => exact .trans i j
theorem pair (p : Path a b) (q : Path c d) : Path (a ⬝ₛ c) (b ⬝ₛ d) :=
  .trans (left p _) (right _ q)

def outer : Tree → Tree
 | s => s
 | ap (ap (ap s f) g) x => f ⬝ₛ x ⬝ₛ (g ⬝ₛ x)
 | ap l r => outer l ⬝ₛ outer r
def develop : Tree → Tree
 | s => s
 | ap (ap (ap s f) g) x => develop f ⬝ₛ develop x ⬝ₛ (develop g ⬝ₛ develop x)
 | ap l r => develop l ⬝ₛ develop r

theorem factor (t : Tree) : Path t (outer t) ∧ Path (outer t) (develop t) := by
  induction t using develop.induct with
  | case1 => exact ⟨.refl _,.refl _⟩
  | case2 f g x i k j =>
    have h := fun {y : Tree} (p : Path y (outer y) ∧ Path (outer y) (develop y)) =>
      Path.trans p.1 p.2
    exact ⟨.single (.root _ _ _),pair (pair (h i) (h k)) (pair (h j) (h k))⟩
  | case3 l r e i j =>
    rw [outer.eq_3 _ _ e, develop.eq_3 _ _ e]
    exact ⟨pair i.1 j.1,pair i.2 j.2⟩
#print axioms factor
end Rounds
