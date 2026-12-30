import RelayPoles
import RelayBank

/- Strengthen only the interpreter of the original Machine.Eval relation.
   Neither the list program nor a finite grid ticket changes. -/
namespace Relay.Debris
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
      (concat (front v r ++ w.flatMap (digit v)) Compile.rear (Orientation.bottom (controller v))).symm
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


#print axioms Relay.Debris.physical
#print axioms Relay.Debris.forward
#print axioms Relay.Debris.load
#print axioms Relay.Debris.initial
#print axioms Relay.Debris.renew
end Relay.Debris
