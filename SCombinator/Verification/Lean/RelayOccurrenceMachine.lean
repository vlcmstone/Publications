import RelayOccurrenceCalls
import RelayResponse

/- The two stack predicates now preserve common roots for developed operands. The abstract
   Machine.Eval relation and all its concrete instances stay unchanged. -/
/- Specialization of RelayRadiusMachine to Tagged.Window.
   The restart now requires the actual old anchor of the marked orbit. -/
namespace Relay.Occurrence
open Bare Bare.Tree Input
open Engine (t d e rho view bridge Y K ret)
open Drive (Big)
open Stacks (Side)
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {x y z p q h k a : Tree} {l r : List Tree}

open Debris (Cargo cargo bt bd be bcell bv bySnap bk bb bret bottom)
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

#print axioms Relay.Occurrence.Pass.trans
#print axioms Relay.Occurrence.Stack.shift
#print axioms Relay.Occurrence.takeLeft
#print axioms Relay.Occurrence.takeRight
#print axioms Relay.Occurrence.peek
end Relay.Occurrence

namespace Relay.Occurrence
open Bare Bare.Tree Input
open Drive (Big)
open Engine (t rho bridge)
open Machine (Eval Large)
open Bank (History)
open Compile (store controller front concat)
open Blocks (Version digit)
open Stacks (Side)
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {x y z p q h k : Tree} {l r o : List Tree} {b : Bool}

open Debris (Cargo cargo bt bd be bcell bv bySnap bk bb bret bottom)
theorem pushF (a : Cargo x) : Cargo (OutputGuard.F ⊛ x) :=
  cargo (Stacks.extend Well.eff a.1) (by intro e; cases e) a.1.2

def Exit (p q : Tree) (b : Bool) (o : List Tree) (start : Tree) : Prop :=
  bif b then o=[] ∧ ∃ x, Cargo x ∧ Runs start (q ⊛ rho p x)
  else ∃ x, Stack .right (Orientation.bottom p) o x ∧ Runs start (q ⊛ t x)
theorem prior (a : Runs x y) (g : Exit p q b o y) : Exit p q b o x := by
  cases b
  · obtain ⟨z,k,h⟩ := g
    exact ⟨z,k,a.trans h⟩
  · obtain ⟨r,z,k,h⟩ := g
    exact ⟨r,z,k,a.trans h⟩

theorem physical (bp : Big p) (h : Eval k l r b o)
    (u : Stack .left q l x) (v : Stack .right (Orientation.bottom p) r x) :
    Exit p q b o (k ⊛ x) := by
  induction h generalizing x with
  | put a f _ ih =>
    exact prior ⟨_,move1 u.size a f⟩ (ih (u.push a) (v.push a))
  | left _ ih =>
    obtain ⟨_,a,g,c⟩ := takeLeft u v
    exact prior c (ih a g)
  | right _ ih =>
    obtain ⟨_,a,g,c⟩ := takeRight u v
    exact prior c (ih a g)
  | peek _ ih =>
    obtain ⟨_,a,g,c⟩ := peek u v
    exact prior c (ih a g)
  | miss =>
    exact ⟨x,v,Runs.trans ⟨_,move2 u.size⟩ (u.empty.1 x u.size)⟩
  | hit =>
    have g := Runs.trans ⟨_,move3 u.size⟩ (v.empty.1 x u.size)
    have j := g.trans ⟨_,move32 u.size bp⟩
    exact ⟨rfl,x,u.size,j.trans (u.empty.2 p x bp u.size)⟩

theorem forward (w : List Bool) (a : Cargo x) :
    ∃ z, Cargo z ∧ Runs (Compile.probe w ⊛ x) (x ⊛ t z) := by
  induction w generalizing x with
  | nil => exact ⟨x,a,_,move2 a⟩
  | cons b w ih =>
    have k : Big (Compile.probe w) := by
      refine ⟨Fabric.probeOK w,?_⟩
      cases w with
      | nil => exact Engine.base.2
      | cons c w => cases c <;> intro e <;> cases e
    cases b
    · obtain ⟨z,g,h⟩ := ih a
      exact ⟨z,g,Runs.trans ⟨_,move41 a k⟩ h⟩
    · obtain ⟨z,g,h⟩ := ih (pushF a)
      exact ⟨z,g,(Runs.trans ⟨_,move42 a k⟩ h).trans ⟨_,move43 a (bt g)⟩⟩

theorem load (a : Cargo p) (g : Large l) :
    Stack .right p l (Input.load l p) := by
  induction l with
  | nil => exact .nil a (.refl _ _)
  | cons h l ih =>
    exact (ih (fun t m => g t (List.mem_cons_of_mem _ m))).push (g h (by simp))


open Rows (State rows)
variable {v : Version} {u : State}
def Memory (v : Version) (s : State) (z : Tree) :=
  ∃ l, History v s l ∧ Stack .right (Orientation.bottom (controller v)) l z

theorem initial (v : Version) (r w : List Bool) :
    Memory v (Local.initial r w) (Start.bank v r w) := by
  have p := Stacks.prog v rows
  obtain ⟨k,d⟩ := Fabric.loaded v r w
  have g : Big (Blocks.body v (store v r) w) := ⟨k,d⟩
  have m : Stack .right (Orientation.bottom (controller v)) (Compile.data v r w)
      (Blocks.body v (store v r) w) := by
    have e : Blocks.body v (store v r) w =
        Input.load (Compile.data v r w) (Orientation.bottom (controller v)) :=
      (Compile.concat (front v r ++ w.flatMap (digit v)) Compile.rear (Orientation.bottom (controller v))).symm
    rw [e]
    exact load (bottom p) (Bank.large v r w)
  have f : Cargo (Start.bank v r w) :=
    cargo ⟨(Fabric.valid v r w).1,by intro h; cases h⟩
      (by intro h; cases h) (by intro h; cases h)
  have c : Cargo (controller v) :=
    ⟨p,(by intro i e; cases e),(by intro i e; cases e)⟩
  exact ⟨_,.init r w,m.shift f ⟨fun _ h => ⟨_,move7 c m.size h⟩,fun _ h => ⟨_,move8 c m.size h⟩⟩⟩

theorem renew (m : Memory v u z) {x} (a : Cargo x) : Memory v u (bridge z x) := by
  obtain ⟨r,h,w⟩ := m
  have k := w.size
  exact ⟨r,h,w.shift (bb k a)
    ⟨fun _ b => ⟨_,move38 k b a⟩,fun _ b => ⟨_,move39 k b a⟩⟩⟩


#print axioms Relay.Occurrence.physical
#print axioms Relay.Occurrence.forward
#print axioms Relay.Occurrence.load
#print axioms Relay.Occurrence.initial
#print axioms Relay.Occurrence.renew
end Relay.Occurrence
