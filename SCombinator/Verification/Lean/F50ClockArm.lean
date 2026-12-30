import F50LastClock
import F50Terminal

/- The physical selector is expanded before either child is read.
   A stop retains the loaded input to the final probe. -/
namespace Fixed50.LastClock
open Bare Bare.Tree Relay Physical
open Relay.Engine (K Y slots)
open Relay.Taps.Model (short)
open Contract (chain)
open Growth (leaves)
open OutputGuard (J)
set_option maxHeartbeats 2600000
set_option maxRecDepth 12288

open Free
open Relay.Look (Label)
open Relay.Report (action)
open Relay.Service (child duo)
open Relay.Canopy (before)
open Simulation (At)
open Subtree (Node)

variable {n : Nat} {p : Fin n} {M : ROM.Machine n} {c : Tape.Cfg n}
  {x y : Tree} {i : Bool} {m : Nat}

def From (p : Fin n) (M : ROM.Machine n) (l : Label n) (x : Tree) :=
  match l.2 with
  | none => ∃ y, Path x y ∧ Node p M l.1 y
  | some w => Clocked x w

theorem cutLast {k : Nat} (h : Beacon.Trace (k+1) x y) :
    ∃ t, Beacon.Trace k x t ∧ ¬Beacon.On t ∧ LeftmostH.L t=some y := by
  induction k generalizing x with
  | zero =>
    cases h with
    | step g s r =>
      cases r
      exact ⟨_,.nil _,g.2.2,s⟩
  | succ n ih =>
    cases h with
    | step g s r =>
      obtain ⟨t,a,b,c⟩ := ih r
      exact ⟨t,.step g s a,b,c⟩

def Last (t y : Tree) (w : Word) :=
  ∃ (z : Tree) (r : List Tree), Probe z r y w ∧
    Beacon.Trace 65 (chain (term z) r) t ∧ ¬Beacon.On t ∧ LeftmostH.L t=some y

theorem ends {w : Word} (h : Clocked x w) :
    ∃ t y, Free.Path x t ∧ Last t y w := by
  obtain ⟨k,z,r,y,e,a⟩ := h
  have b := a
  obtain ⟨_,_,_,_,_,_,_,tr⟩ := b
  obtain ⟨t,u,v,g⟩ := cutLast (k:=65) tr
  exact ⟨t,y,Divide.path (e.comp u),z,r,a,u,v,g⟩

theorem persistent {w : Word} (h : Last x y w) :
    ¬Beacon.On x ∧ LeftmostH.Step x y ∧
      ∀ t, Free.Path y t → Beacon.On t ∧ Durable.read t=w := by
  obtain ⟨z,r,⟨l,_,rfl,note,_⟩,_,off,g⟩ := h
  exact ⟨off,LeftmostH.sound g,fun _ e => ⟨Beacon.remain e,Durable.forever (Beacon.marked note) e⟩⟩

theorem arm (s : Fin n) (r l : Word) (tr : Beacon.Trace m x y)
    (u : At rows (.run (child (before (Cycle.scan p s r l (file p M))) i)) y) :
    From p M (action M i (Cycle.config s r l)) x := by
  unfold action
  change From p M (match M i s (Tape.top r) with
    | none => (Cycle.config s r l,some (Cycle.result (Cycle.config s r l)))
    | some (a,b,d) => (Tape.move (Cycle.config s r l) a b d,none)) x
  cases e : M i s (Tape.top r) with
  | none =>
    obtain ⟨b,v,halt,out⟩ := Cycle.stop p s M [] r l i e
    obtain ⟨_,_,f,a⟩ := Simulation.walk Result.verified u (Subtree.read v)
    have h : (Rows.embed b).pc = .stop := by change Rows.label b.p = _;rw [halt];rfl
    obtain ⟨k,z,t,q,_,_,bypass,d⟩ := stop a h
    change Probe z t q b.out at d
    rw [out] at d
    exact prepend (tr.comp f) ⟨k+10,z,t,q,bypass,d⟩
  | some b =>
    obtain ⟨a,b,d⟩ := b
    have v := Cycle.step p s a M [] r l i b d e
    obtain ⟨_,_,f,a'⟩ := Simulation.walk Result.verified u (Subtree.read v)
    exact ⟨_,Divide.path (tr.comp f),_,⟨a,Decision.newR b d r l,Decision.newL b d l,
      (Cycle.effect s a r l b d).symm,rfl⟩,a'⟩

theorem divide (g : Node p M c x) :
    ∃ (br : Bool → Tree) (r : List Tree), Path x (duo (br false) (br true) r) ∧
      ∀ i, From p M (action M i c) (br i) := by
  obtain ⟨_,⟨s,r,l,rfl,rfl⟩,k⟩ := g
  obtain ⟨j,h,_,d⟩ := Canopy.scanStep p s r l (file p M)
  obtain ⟨_,_,_,tr,a⟩ := Simulation.oldStep Result.verified k h
  obtain ⟨br,tail,v,t⟩ := Divide.branch Result.verified a d rfl
  refine ⟨br,tail,(Divide.path tr).trans v,?_⟩
  intro i
  obtain ⟨_,_,_,f,w⟩ := t i
  exact arm s r l f w

#print axioms Fixed50.LastClock.cutLast
#print axioms Fixed50.LastClock.ends
#print axioms Fixed50.LastClock.persistent
#print axioms Fixed50.LastClock.arm
#print axioms Fixed50.LastClock.divide
end Fixed50.LastClock
