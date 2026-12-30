import RelayStacks

namespace Relay.Machine
open Bare Bare.Tree Input Drive Engine Stacks
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {x y z p q h k : Tree} {l r o : List Tree} {b : Bool}

inductive Eval : Tree → List Tree → List Tree → Bool → List Tree → Prop where
  | put {h k : Tree} {l r : List Tree} {b : Bool} {o : List Tree} : Big h → Big k → Eval k (h::l) (h::r) b o →
      Eval (I k [S,OutputGuard.T,D3 h]) l r b o
  | left {h : Tree} {l r : List Tree} {b : Bool} {o : List Tree} : Eval h l r b o → Eval A (h::l) r b o
  | right {h : Tree} {l r : List Tree} {b : Bool} {o : List Tree} : Eval h l r b o → Eval B l (h::r) b o
  | peek {h : Tree} {l r : List Tree} {b : Bool} {o : List Tree} : Eval h l (h::r) b o → Eval G l (h::r) b o
  | miss (r : List Tree) : Eval A [] r false r
  | hit : Eval B [] [] true []

/-- A terminating left exit cannot read beyond its initial right list.
    Any continuation may be attached verbatim. -/
theorem frame (h : Eval k l r false o) (tail : List Tree) :
    Eval k l (r++tail) false (o++tail) := by
  generalize e : false = b at h ⊢
  induction h with
  | put a f _ ih => exact .put a f (ih e)
  | left _ ih => exact .left (ih e)
  | right _ ih => exact .right (ih e)
  | peek _ ih => exact .peek (ih e)
  | miss => exact .miss _
  | hit => contradiction

def Large (r : List Tree) := ∀ t ∈ r, Big t
theorem install (a : Big k) {w} (j : Large w) (g : Eval k (w++l) (w++r) b o) :
    Eval (op k w) l r b o := by
  induction w generalizing k with
  | nil => exact g
  | cons h w ih =>
    have u := j h (by simp)
    have v : Big (I k [S,OutputGuard.T,D3 h]) :=
      ⟨Well.inst a.1 (by simp [Well.triple u.1]),by intro e; cases e⟩
    have d : Eval k (h::(w++l)) (h::(w++r)) b o := g
    exact ih v (fun _ m => j _ (List.mem_cons_of_mem _ m)) (.put u a d)

def Exit (p q : Tree) (b : Bool) (o : List Tree) (start : Tree) : Prop :=
  bif b then o=[] ∧ ∃ x, Big x ∧ Runs start (q ⊛ rho p x)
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
    obtain ⟨_,a,g,c⟩ := Stacks.peek u v
    exact prior c (ih a g)
  | miss =>
    exact ⟨x,v,Runs.trans ⟨_,move2 u.size⟩ (u.empty.1 x u.size)⟩
  | hit =>
    have g := Runs.trans ⟨_,move3 u.size⟩ (v.empty.1 x u.size)
    have j := g.trans ⟨_,move32 u.size bp⟩
    exact ⟨rfl,x,u.size,j.trans (u.empty.2 p x bp u.size)⟩

theorem forward (w : List Bool) (a : Big x) :
    ∃ z, Big z ∧ Runs (Compile.probe w ⊛ x) (x ⊛ t z) := by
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
    · obtain ⟨z,g,h⟩ := ih (extend Well.eff a)
      exact ⟨z,g,(Runs.trans ⟨_,move42 a k⟩ h).trans ⟨_,move43 a (bt g)⟩⟩

theorem load (a : Big p) (g : Large l) :
    Stack .right p l (Input.load l p) := by
  induction l with
  | nil => exact .nil a (.refl _ _)
  | cons h l ih =>
    exact (ih (fun t m => g t (List.mem_cons_of_mem _ m))).push (g h (by simp))

#print axioms Relay.Machine.frame
#print axioms Relay.Machine.install
#print axioms Relay.Machine.physical
#print axioms Relay.Machine.forward
#print axioms Relay.Machine.load
end Relay.Machine
