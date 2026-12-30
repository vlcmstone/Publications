import RelayEngine

/- Two independent projections of one physical carrier. Only d and e
   are ever promised by the right projection of a Relay bridge. -/
namespace Relay.Stacks
open Bare Bare.Tree Engine Drive Input
open Blocks (Version)
open Well (OK appOK)
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {x y z p q h k a : Tree} {l r : List Tree}

theorem extend (f : OK x) (g : Big y) : Big (x ⊛ y) :=
  ⟨appOK f g.1 g.2,by simp⟩
theorem liftU (f : OK x) : Big (U x) := ⟨Well.unary f,by simp [U]⟩
theorem bt (f : Big x) : Big (t x) := extend Well.tee f
theorem bs (f : Big x) : Big (s x) := liftU (bt f).1
theorem bd (f : Big x) : Big (d x) := liftU (extend (Well.triple Well.atom) f).1
theorem be (f : Big x) : Big (e x) := liftU (extend (Well.unary Well.eff) f).1
theorem bcell (f : Big x) (g : Big y) : Big (cell x y) :=
  extend (Well.triple f.1) (bt (liftU g.1))
theorem bv (f : Big x) (g : Big y) : Big (view x y) :=
  extend g.1 (extend (bt (liftU f.1)).1 g)
theorem br (f : Big p) (g : Big z) : Big (rho p z) := by
  have ds : Big (d S) :=
    liftU (Well.pair (Well.unary Well.tee) Well.atom (by simp [Lock.core]))
  exact extend (Well.unary (extend (bs f).1 ds).1) (bd g)
theorem bySnap (f : Big q) (g : Big x) : Big (Y q x) := extend (Fabric.saved f.1) (bs g)
theorem bk (f : Big h) (g : Big y) : Big (K h y) :=
  extend (extend (Well.triple Well.atom) (liftU (Well.unary f.1))).1 (bs g)
theorem bb (f : Big x) (g : Big z) : Big (bridge x z) := extend (bs f).1 (bt g)
theorem bret (f : Big y) (g : Big z) : Big (ret y z) := extend (bs f).1 g
theorem prog (v : Version) (w : List Rows.Row) : Big (Compile.program v w) :=
  ⟨Fabric.compiled v w,Fabric.compiledNe v w⟩
theorem bottom (f : Big p) : Big (Orientation.bottom p) :=
  ⟨Well.bottom f.1 f.2,by simp [Orientation.bottom]⟩

inductive Side where | left | right
def Pass : Side → Tree → Tree → Prop
  | .left,x,y =>
    (∀ z, Big z → Runs (x ⊛ t z) (y ⊛ t z)) ∧
    (∀ p z, Big p → Big z → Runs (x ⊛ rho p z) (y ⊛ rho p z))
  | .right,x,y =>
    (∀ z, Big z → Runs (x ⊛ d z) (y ⊛ d z)) ∧
    (∀ z, Big z → Runs (x ⊛ e z) (y ⊛ e z))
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
  | nil {x : Tree} : Big x → Pass i x base → Stack i base [] x
  | cons {x h y : Tree} {l : List Tree} : Big x → Big h → Stack i base l y → Pass i x (cell h y) →
      Stack i base (h::l) x

theorem Stack.size (a : Stack i p l x) : Big x := by
  cases a with
  | nil f _ => exact f
  | cons f _ _ _ => exact f
theorem Stack.shift (a : Stack i p l x) (g : Big y) (e : Pass i y x) : Stack i p l y := by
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

#print axioms Relay.Stacks.Pass.trans
#print axioms Relay.Stacks.Stack.shift
#print axioms Relay.Stacks.takeLeft
#print axioms Relay.Stacks.takeRight
#print axioms Relay.Stacks.peek
end Relay.Stacks
