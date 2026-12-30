import RelayTransit
import RelayLedger

/- L and R carry exactly the two commands admitted at their respective
   projections. No size, well-formedness or timing assumptions on holes. -/
namespace Relay.Reach
open Bare Bare.Tree Engine Envelope Transit Input Machine
open Stacks (Side)
open _root_.Relay.Ledger (response)
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
variable {x y z p q h k : Tree} {l r o : List Tree} {i : Side} {b : Bool}

def Pass : Side → Tree → Tree → Prop
  | .left,x,y =>
    (∀ z, Path 2 2 (x ⊛ t z) (y ⊛ t z)) ∧
    (∀ p z, Path 5 5 (x ⊛ rho p z) (y ⊛ rho p z))
  | .right,x,y =>
    (∀ z, Path 3 3 (x ⊛ d z) (y ⊛ d z)) ∧
    (∀ z, Path 4 4 (x ⊛ e z) (y ⊛ e z))
theorem Pass.refl (i : Side) (x : Tree) : Pass i x x := by
  cases i
  · exact ⟨fun _ => .refl _ _,fun _ _ => .refl _ _⟩
  · exact ⟨fun _ => .refl _ _,fun _ => .refl _ _⟩
theorem Pass.trans (a : Pass i x y) (b : Pass i y z) : Pass i x z := by
  cases i
  · exact ⟨fun v => (a.1 v).trans (b.1 v),fun f g => (a.2 f g).trans (b.2 f g)⟩
  · exact ⟨fun v => (a.1 v).trans (b.1 v),fun v => (a.2 v).trans (b.2 v)⟩

inductive Stack (i : Side) (base : Tree) : List Tree → Tree → Prop where
  | nil {x : Tree} : Pass i x base → Stack i base [] x
  | cons {x h y : Tree} {l : List Tree} : Stack i base l y → Pass i x (cell h y) →
      Stack i base (h::l) x
theorem Stack.shift (a : Stack i p l x) (g : Pass i y x) : Stack i p l y := by
  cases a with
  | nil b => exact .nil (g.trans b)
  | cons c b => exact .cons c (g.trans b)
theorem Stack.push (a : Stack i p l x) (h : Tree) : Stack i p (h::l) (cell h x) :=
  .cons a (.refl _ _)
theorem Stack.empty (a : Stack i p [] x) : Pass i x p := by
  cases a with | nil b => exact b
theorem loaded (l : List Tree) (p : Tree) : Stack .right p l (Input.load l p) := by
  induction l with
  | nil => exact .nil (.refl _ _)
  | cons h _ ih => exact ih.push h

def Call (t : Nat) (x y : Tree) := Path 8 t x y ∧ Path 9 t x y
theorem Call.follow {a b : Nat} (f : Call a x y) (g : Path a b y z) : Call b x z :=
  ⟨f.1.trans g,f.2.trans g⟩
theorem Aop (u : Tree) : Call 2 (A ⊛ u) (u ⊛ t u) := ⟨p2_8_2 u,p2_9_2 u⟩
theorem Bop (u : Tree) : Call 3 (B ⊛ u) (u ⊛ d u) := ⟨p3_8_3 u,p3_9_3 u⟩
theorem Cop (u : Tree) : Call 4 (G ⊛ u) (u ⊛ e u) := ⟨p4_8_4 u,p4_9_4 u⟩

theorem takeLeft (u : Stack .left p (h::l) x) (v : Stack .right q r x) :
    ∃ z, Stack .left p l z ∧ Stack .right q r z ∧ Call 9 (A ⊛ x) (h ⊛ z) := by
  cases u with
  | @cons _ _ y _ g c =>
    exact ⟨view y (t x), g.shift ⟨p9_2_2 y x,fun p z => p10_5_5 y x z p⟩,
      v.shift ⟨p11_3_3 y x,p12_4_4 y x⟩,
      ((Aop x).follow (c.1 x)).follow (p5_2_9 y (t x) h)⟩
theorem takeRight (u : Stack .left p l x) (v : Stack .right q (h::r) x) :
    ∃ z, Stack .left p l z ∧ Stack .right q r z ∧ Call 9 (B ⊛ x) (h ⊛ z) := by
  cases v with
  | @cons _ _ y _ g c =>
    exact ⟨view y (d x),u.shift ⟨p13_2_2 y x,fun p z => p14_5_5 y x z p⟩,
      g.shift ⟨p15_3_3 y x,p16_4_4 y x⟩,
      ((Bop x).follow (c.1 x)).follow (p5_3_9 y (d x) h)⟩
theorem peek (u : Stack .left p l x) (v : Stack .right q (h::r) x) :
    ∃ z, Stack .left p l z ∧ Stack .right q (h::r) z ∧ Call 9 (G ⊛ x) (h ⊛ z) := by
  have old := v
  cases v with
  | @cons _ _ y _ g c =>
    exact ⟨view y (e x),u.shift ⟨p17_2_2 y x,fun p z => p18 y x z p⟩,
      old.shift ⟨p19_3_3 y x,p20_4_4 y x⟩,
      ((Cop x).follow (c.2 x)).follow (p5_4_9 y (e x) h)⟩

def target (b : Bool) : Nat := bif b then 5 else 2
def Exit (p q : Tree) (b : Bool) (o : List Tree) (start : Tree) : Prop :=
  ∃ x, (b = false → Stack .right (Orientation.bottom p) o x) ∧
    Call (target b) start (q ⊛ response p x b)
theorem prior (a : Call 9 x y) (g : Exit p q b o y) : Exit p q b o x := by
  obtain ⟨x,h,r⟩ := g
  exact ⟨x,h,a.follow r.2⟩
theorem physical (h : Eval k l r b o)
    (u : Stack .left q l x) (v : Stack .right (Orientation.bottom p) r x) :
    Exit p q b o (k ⊛ x) := by
  induction h generalizing x with
  | @put h k _ _ _ _ _ _ _ ih =>
    exact prior ⟨p1_8_9 x h k,p1_9_9 x h k⟩ (ih (u.push h) (v.push h))
  | left _ ih =>
    obtain ⟨_,a,g,c⟩ := takeLeft u v
    exact prior c (ih a g)
  | right _ ih =>
    obtain ⟨_,a,g,c⟩ := takeRight u v
    exact prior c (ih a g)
  | peek _ ih =>
    obtain ⟨_,a,g,c⟩ := peek u v
    exact prior c (ih a g)
  | miss => exact ⟨x,fun _ => v,(Aop x).follow (u.empty.1 x)⟩
  | hit =>
    have g := ((Bop x).follow (v.empty.1 x)).follow (p32_3_5 x p)
    exact ⟨x,by intro h; contradiction,g.follow (u.empty.2 p x)⟩

#print axioms Relay.Reach.Pass.trans
#print axioms Relay.Reach.loaded
#print axioms Relay.Reach.takeLeft
#print axioms Relay.Reach.takeRight
#print axioms Relay.Reach.peek
#print axioms Relay.Reach.physical
end Relay.Reach
