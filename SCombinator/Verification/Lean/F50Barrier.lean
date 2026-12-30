import F50Return

/- A test on all finite developments of a single padded term.
   The final three arguments are the literal S, not variables. -/
namespace Fixed50.Barrier
open Bare Bare.Tree Relay Free LeftmostH
open Relay.Fibre (Live)
open Contract (chain)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {x y z a b : Tree}
def test (x : Tree) := app (app (app x S) S) S
def Safe (x : Tree) := ∀ y, Path (test x) y → ∃ z, y=test z
def Product (x : Tree) := ∀ (r : List Tree) (y : Tree),
   Path (chain x r) y ↔ ∃ z s, y=chain z s ∧ Path x z ∧ Rel r s

theorem product (h : Live x) : Product x := by
  intro r y
  refine ⟨Fibre.separate h,?_⟩
  rintro ⟨z,s,rfl,f,k⟩
  exact under f k

theorem testOf (h : Product x) : Safe x := by
  intro y p
  obtain ⟨z,s,rfl,_,a⟩ := (h [S,S,S] y).mp p
  cases a with
  | cons c e =>
    cases e with
    | cons d f =>
      cases f with
      | cons j g =>
        cases g
        rw [Shield.fixed c,Shield.fixed d,Shield.fixed j]
        exact ⟨_,rfl⟩

theorem fromTest (h : Safe x) (g : Path x y) : Safe y :=
  fun _ e => h _ ((under g (same [S,S,S])).trans e)

theorem wide (h : Safe x) : 3≤ar x := by
  cases x with
  | S =>
    obtain ⟨_,e⟩ := h _ (.more (.here S S S) (.nil _))
    cases e
  | app x b =>
    cases x with
    | S =>
      obtain ⟨_,e⟩ := h _ (.more (.left S (.here b S S)) (.nil _))
      cases e
    | app f a =>
      cases f with
      | S =>
        obtain ⟨_,e⟩ := h _ (.more (.left S (.left S (.here a b S))) (.nil _))
        cases e
      | app => simp [ar]

theorem live (h : Safe x) : Live x := by
  intro n
  induction n with
  | zero => exact ⟨x,rfl⟩
  | succ n ih =>
    obtain ⟨y,e⟩ := ih
    obtain ⟨u,f,_⟩ := active y (wide (fromTest h (Free.path e)))
    exact ⟨_,by rw [orbit,e];exact f⟩

theorem productive_iff_three_leaves : Live x ↔ Safe x :=
  ⟨fun h => testOf (product h),live⟩
theorem cone_product : Live x ↔ Product x :=
  ⟨product,fun h => live (testOf h)⟩

theorem sharp :
    (∀ y, Path (app (app S S) S) y → y=app (app S S) S) ∧ ¬Live S := by
  refine ⟨?_,fun h => ?_⟩
  · intro y p
    obtain ⟨a,b,rfl,u,v⟩ := Shield.pair p
    rw [Shield.fixed u,Shield.fixed v]
  · have := h.wide
    simp [ar] at this

theorem afterTwo {t : Tree} {l : List Tree} (h : Returns.D (Input.I t l))
    (u : b ≠ S) (a x : Tree) : Live (app (Input.I t (a::b::l)) x) := by
  have stable := Returns.inst_productive (x:=app a x) h u (by simp)
  have f : H (app (Input.I t (a::b::l)) x) =
      some (app (app (app S (Input.I t (b::l))) x) (app a x)) := rfl
  have g : H (app (app (app S (Input.I t (b::l))) x) (app a x)) =
      some (app (app (Input.I t (b::l)) (app a x)) (app x (app a x))) := rfl
  exact (stable.ap _).up (.more (headStep f) (.more (headStep g) (.nil _)))

#print axioms Fixed50.Barrier.product
#print axioms Fixed50.Barrier.testOf
#print axioms Fixed50.Barrier.wide
#print axioms Fixed50.Barrier.live
#print axioms Fixed50.Barrier.productive_iff_three_leaves
#print axioms Fixed50.Barrier.cone_product
#print axioms Fixed50.Barrier.sharp
#print axioms Fixed50.Barrier.afterTwo
end Fixed50.Barrier
