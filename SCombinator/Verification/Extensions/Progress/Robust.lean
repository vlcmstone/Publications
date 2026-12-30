import Std
namespace Robust
variable {X : Type} {R : X → X → Prop} {g : Nat → X}
theorem tail (step : ∀ i, R (g i) (g (i+1)))
    (cof : ∀ u, R (g 0) u → ∃ i, R u (g i))
    (P : X → Prop) (stable : ∀ x y, R x y → P x → P y)
    (witness : ∃ u, R (g 0) u ∧ P u) :
    ∃ i, ∀ n ≥ i, P (g n) := by
  obtain ⟨u, hu, hp⟩ := witness
  obtain ⟨i, hi⟩ := cof u hu
  refine ⟨i, ?_⟩
  intro n hn
  induction hn with
  | refl => exact stable _ _ hi hp
  | step _ ih => exact stable _ _ (step _) ih

theorem finiteTail {A : Type} (P : A → Nat → Prop)
    (h : ∀ a, ∃ i, ∀ n ≥ i, P a n) (L : List A) :
    ∃ i, ∀ n ≥ i, ∀ a ∈ L, P a n := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨i, hi⟩ := h a
    obtain ⟨j, hj⟩ := ih
    refine ⟨max i j, ?_⟩
    intro n hn b hb
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact hi n (by omega)
    · exact hj n (by omega) b hmem

-- Equality of the entire trace for inputs equal under all substitutions.
def profile {Q : Type} (w : List Bool) (f : Bool → Q → Q) (q : Q) :=
  w.foldr f q
theorem trace {Q Y : Type} (u v : List Bool)
    (eq : profile (Q := Q) u = profile v)
    (d : Nat → Bool → Q → Q) (z : Nat → Q) (out : Nat → Q → Y) :
    (fun n => out n (profile u (d n) (z n))) =
    (fun n => out n (profile v (d n) (z n))) := by
  rw [eq]

inductive Tree where
  | s
  | ap (x y : Tree)
  deriving DecidableEq
open Tree
local infixl:65 " ⬝ₛ " => Tree.ap
def fire : Tree → Option Tree
  | .ap (.ap (.ap .s x) y) z => some (x ⬝ₛ z ⬝ₛ (y ⬝ₛ z))
  | _ => none
def normal : Tree → Bool
  | .s => true
  | .ap x y => (fire (x ⬝ₛ y)).isNone && normal x && normal y
def inner : Tree → Tree
  | .s => .s
  | .ap x y => if normal x && normal y then (fire (x ⬝ₛ y)).getD (x ⬝ₛ y)
    else inner x ⬝ₛ inner y
def T := s ⬝ₛ s
def F := T ⬝ₛ s
def J := F ⬝ₛ s ⬝ₛ F ⬝ₛ F
def H := s ⬝ₛ F ⬝ₛ (T ⬝ₛ F)
theorem delayed : normal H = true ∧ normal F = true ∧
    inner (inner J) = H ⬝ₛ F ∧ normal (H ⬝ₛ F) = false := by decide
theorem split (x y : Tree) (h : normal x = false ∨ normal y = false) :
    inner (x ⬝ₛ y) = inner x ⬝ₛ inner y := by
  rcases h with h | h <;> simp [inner, h]
theorem barrier (x y : Nat → Tree) (hx : ∀ n, inner (x n) = x (n+1))
    (hy : ∀ n, inner (y n) = y (n+1))
    (bad : ∀ n, normal (x n) = false ∨ normal (y n) = false) :
    ∀ n, inner (x n ⬝ₛ y n) = x (n+1) ⬝ₛ y (n+1) := by
  intro n
  rw [split _ _ (bad n), hx, hy]
#print axioms tail
#print axioms finiteTail
#print axioms trace
#print axioms delayed
#print axioms barrier
end Robust
