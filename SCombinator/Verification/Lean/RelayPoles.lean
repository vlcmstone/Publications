import RelayCharges

/- Refine the two projections of Relay.Stacks. A request can use an arbitrary
   legal element h. Only the physical carrier needs the extra exclusions. -/
namespace Relay.Debris
open Bare Bare.Tree Input
open Engine (t d e rho view bridge Y K ret)
open Drive (Big)
open Stacks (Side)
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {x y z p q h k a : Tree} {l r : List Tree}

theorem bt (f : Cargo x) : Cargo (t x) :=
  cargo (Stacks.bt f.1) (by intro h; cases h) f.1.2
theorem single {u : Tree} (g : Big (U (u ⊛ x))) (h : x ≠ S) : Cargo (U (u ⊛ x)) := by
  refine ⟨g,fun _ e => h (app.inj (app.inj e).2).2,?_⟩
  intro i e
  cases e
theorem bd (f : Cargo x) : Cargo (d x) := single (Stacks.bd f.1) f.1.2
theorem be (f : Cargo x) : Cargo (e x) := single (Stacks.be f.1) f.1.2
theorem bcell (f : Big x) (g : Cargo y) : Cargo (cell x y) :=
  cargo (Stacks.bcell f g.1) (by intro h; cases h) (by intro h; cases h)
theorem bv (f : Cargo x) (g : Cargo y) : Cargo (view x y) :=
  cargo (Stacks.bv f.1 g.1) g.1.2 (by intro h; cases h)
theorem bySnap (f : Big q) (g : Cargo x) : Cargo (Y q x) :=
  cargo (Stacks.bySnap f g.1) (by intro h; cases h) (by intro h; cases h)
theorem bk (f : Big h) (g : Cargo y) : Cargo (K h y) :=
  cargo (Stacks.bk f g.1) (by intro h; cases h) (by intro h; cases h)
theorem bb (f : Cargo x) (g : Cargo z) : Cargo (bridge x z) :=
  cargo (Stacks.bb f.1 g.1) (by intro h; cases h) (by intro h; cases h)
theorem bret (f : Cargo y) (g : Big z) : Cargo (ret y z) :=
  cargo (Stacks.bret f.1 g) (by intro h; cases h) g.2
theorem bottom (f : Big p) : Cargo (Orientation.bottom p) :=
  cargo (Stacks.bottom f) (by intro h; cases h) (by intro h; cases h)

def Pass : Side → Tree → Tree → Prop
  | .left,x,y =>
    (∀ z, Cargo z → Runs (x ⊛ t z) (y ⊛ t z)) ∧
    (∀ p z, Big p → Cargo z → Runs (x ⊛ rho p z) (y ⊛ rho p z))
  | .right,x,y =>
    (∀ z, Cargo z → Runs (x ⊛ d z) (y ⊛ d z)) ∧
    (∀ z, Cargo z → Runs (x ⊛ e z) (y ⊛ e z))
variable {i : Side}
theorem Pass.refl (i : Side) (x : Tree) : Pass i x x := by
  cases i
  · exact ⟨fun _ _ => .refl _,fun _ _ _ _ => .refl _⟩
  · exact ⟨fun _ _ => .refl _,fun _ _ => .refl _⟩
theorem Pass.trans (a : Pass i x y) (b : Pass i y z) : Pass i x z := by
  cases i
  · exact ⟨fun _ v => (a.1 _ v).trans (b.1 _ v),
      fun _ _ f g => (a.2 _ _ f g).trans (b.2 _ _ f g)⟩
  · exact ⟨fun _ v => (a.1 _ v).trans (b.1 _ v),fun _ v => (a.2 _ v).trans (b.2 _ v)⟩

inductive Stack (i : Side) (base : Tree) : List Tree → Tree → Prop where
  | nil {x : Tree} : Cargo x → Pass i x base → Stack i base [] x
  | cons {x h y : Tree} {l : List Tree} : Cargo x → Big h → Stack i base l y → Pass i x (cell h y) →
      Stack i base (h::l) x

theorem Stack.size (a : Stack i p l x) : Cargo x := by
  cases a with
  | nil f _ => exact f
  | cons f _ _ _ => exact f
theorem Stack.shift (a : Stack i p l x) (g : Cargo y) (e : Pass i y x) : Stack i p l y := by
  cases a with
  | nil _ b => exact .nil g (e.trans b)
  | cons _ j c b => exact .cons g j c (e.trans b)
theorem Stack.push (a : Stack i p l x) (g : Big h) : Stack i p (h::l) (cell h x) :=
  .cons (bcell g a.size) g a (.refl _ _)
theorem Stack.empty (a : Stack i p [] x) : Pass i x p := by
  cases a with | nil _ b => exact b

theorem takeLeft (u : Stack .left p (h::l) x) (v : Stack .right q r x) :
    ∃ z, Stack .left p l z ∧ Stack .right q r z ∧ Runs (A ⊛ x) (h ⊛ z) := by
  cases u with
  | cons a f b c =>
    have g := b.size
    have i := bv g (bt a)
    exact ⟨_,b.shift i ⟨fun _ j => ⟨_,move9 g a j⟩,fun _ _ m j => ⟨_,move10 g a j m⟩⟩,
      v.shift i ⟨fun _ j => ⟨_,move11 g a j⟩,fun _ j => ⟨_,move12 g a j⟩⟩,
      (Runs.trans ⟨_,move2 a⟩ (c.1 _ a)).trans ⟨_,move5 g (bt a) f⟩⟩
theorem takeRight (u : Stack .left p l x) (v : Stack .right q (h::r) x) :
    ∃ z, Stack .left p l z ∧ Stack .right q r z ∧ Runs (B ⊛ x) (h ⊛ z) := by
  cases v with
  | cons a f b c =>
    have g := b.size
    have i := bv g (bd a)
    exact ⟨_,u.shift i ⟨fun _ j => ⟨_,move13 g a j⟩,fun _ _ m j => ⟨_,move14 g a j m⟩⟩,
      b.shift i ⟨fun _ j => ⟨_,move15 g a j⟩,fun _ j => ⟨_,move16 g a j⟩⟩,
      (Runs.trans ⟨_,move3 a⟩ (c.1 _ a)).trans ⟨_,move5 g (bd a) f⟩⟩
theorem peek (u : Stack .left p l x) (v : Stack .right q (h::r) x) :
    ∃ z, Stack .left p l z ∧ Stack .right q (h::r) z ∧ Runs (G ⊛ x) (h ⊛ z) := by
  have old := v
  cases v with
  | cons a f b c =>
    have g := b.size
    have i := bv g (be a)
    exact ⟨_,u.shift i ⟨fun _ j => ⟨_,move17 g a j⟩,fun _ _ m j => ⟨_,move18 g a j m⟩⟩,
      old.shift i ⟨fun _ j => ⟨_,move19 g a j⟩,fun _ j => ⟨_,move20 g a j⟩⟩,
      (Runs.trans ⟨_,move4 a⟩ (c.2 _ a)).trans ⟨_,move5 g (be a) f⟩⟩

#print axioms Relay.Debris.Pass.trans
#print axioms Relay.Debris.Stack.shift
#print axioms Relay.Debris.takeLeft
#print axioms Relay.Debris.takeRight
#print axioms Relay.Debris.peek
end Relay.Debris
