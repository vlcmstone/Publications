import F50EightCounts
import F50ClockLaw
import F50StructuralBank

/- Specialization of the launch, the two arms and the eight-clock
   demonstration to the structural proof. No invocation of the old
   per-action certificates or of the publication union law. -/
namespace Fixed50.Subtree
open Bare Bare.Tree Relay Physical Free
open Simulation (At)
open Relay.Fibre (Live)
open Contract (chain)
open Relay.Service (child duo)
open Relay.Canopy (before)
open OutputGuard (J)
open LeftmostH (Step)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

variable {n : Nat} {p q : Fin n} {M : ROM.Machine n} {c : Tape.Cfg n}
  {i : Bool} {x y t : Tree} {w z : Word} {m : Nat}


theorem startHere (p : Fin n) (M : ROM.Machine n) (z : Word) :
    ∃ x, Path (atInput p M z) (chain x (extra (channel (file p M) z))) ∧
      Node p M (Contract.input p z) x := by
  let w := channel (file p M) z
  let d := Safety.body w
  have boot : Path (atInput p M z) (chain (Safety.core w) (extra w)) :=
    .more (headStep (b:=app (BinaryShell.seed controller d) (Boot.pad d)) rfl)
    (.more (headStep (b:=app (BinaryShell.mid controller d) (Boot.pad d)) rfl)
    (.more (headStep rfl) (.nil _)))
  obtain ⟨_,_,_,e,k⟩ := Simulation.charged Reserves.laws (file p M) z
  exact ⟨_,boot.trans (Free.under (Divide.path e) (Free.same _)),_,Cycle.init p M [] z,k⟩


end Fixed50.Subtree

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


theorem sideHere (s : Fin n) (r l : Word) (tr : Beacon.Trace m x y)
    (u : At rows (.run (child (before (Cycle.scan p s r l (file p M))) i)) y) :
    From p M (action M i (Cycle.config s r l)) x := by
  unfold action
  change From p M (match M i s (Tape.top r) with
    | none => (Cycle.config s r l,some (Cycle.result (Cycle.config s r l)))
    | some (a,b,d) => (Tape.move (Cycle.config s r l) a b d,none)) x
  cases e : M i s (Tape.top r) with
  | none =>
    obtain ⟨b,v,halt,out⟩ := Cycle.stop p s M [] r l i e
    obtain ⟨_,_,f,a⟩ := Simulation.walk Reserves.laws u (Subtree.read v)
    have h : (Rows.embed b).pc = .stop := by change Rows.label b.p = _;rw [halt];rfl
    obtain ⟨k,z,t,q,_,_,bypass,d⟩ := stopPaid Reserves.laws a h
    change Probe z t q b.out at d
    rw [out] at d
    exact prepend (tr.comp f) ⟨k+10,z,t,q,bypass,d⟩
  | some b =>
    obtain ⟨a,b,d⟩ := b
    have v := Cycle.step p s a M [] r l i b d e
    obtain ⟨_,_,f,a'⟩ := Simulation.walk Reserves.laws u (Subtree.read v)
    exact ⟨_,Divide.path (tr.comp f),_,⟨a,Decision.newR b d r l,Decision.newL b d l,
      (Cycle.effect s a r l b d).symm,rfl⟩,a'⟩

theorem partHere (g : Node p M c x) :
    ∃ (br : Bool → Tree) (r : List Tree), Path x (duo (br false) (br true) r) ∧
      ∀ i, From p M (action M i c) (br i) := by
  obtain ⟨_,⟨s,r,l,rfl,rfl⟩,k⟩ := g
  obtain ⟨j,h,_,d⟩ := Canopy.scanStep p s r l (file p M)
  obtain ⟨_,_,_,tr,a⟩ := Simulation.oldStep Reserves.laws k h
  obtain ⟨br,tail,v,t⟩ := Divide.branch Reserves.laws a d rfl
  refine ⟨br,tail,(Divide.path tr).trans v,?_⟩
  intro i
  obtain ⟨_,_,_,f,w⟩ := t i
  exact sideHere s r l f w


end Fixed50.LastClock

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
open Relay.Fibre (Live)
open Cube (Layout Mask Incl Cost gap)
open Subtree (Node Complete project appendCut)

variable {n : Nat} {p : Fin n} {M : ROM.Machine n}
  {x y : Tree} {d e : List (Nat × Word)} {f g : Mask → Tree}


theorem stageHere {l} (plan : Complete M l d) (h : From p M l x) : Staged x d := by
  induction plan generalizing x with
  | endAt j c w =>
    change Clocked x w at h
    obtain ⟨k,z,r,u,a,b⟩ := h
    have keep := b
    obtain ⟨l,_,rfl,_,_,_,_,tr⟩ := keep
    obtain ⟨t,c,off,step⟩ := cutLast (k:=65) tr
    have live := (running (r:=l)).up (Divide.path tr)
    refine ⟨_,_,Divide.path a,live,Gate.firstTerminal j (Divide.path c) off
      (LeftmostH.sound step),?_⟩
    intro i v m
    cases List.mem_singleton.mp m
    exact ⟨[],z,r,t,_,rfl,b,c,off,step,fun _ => rfl⟩
  | @fork d e c _ _ ih jh =>
    change ∃ t, Path x t ∧ Node p M c t at h
    obtain ⟨t,k,z⟩ := h
    obtain ⟨br,r,u,b⟩ := partHere z
    obtain ⟨a,F,q,v,m,hf⟩ := ih (b false)
    obtain ⟨a',G,q',_,m',hg⟩ := jh (b true)
    have path := (k.trans u).trans (Free.under (q.pair q') (Free.same r))
    refine ⟨_,_,path,(v.ap a').extra r,?_,(hf.join hg).extend r⟩
    rw [List.map_append]
    exact Gate.tail (Layout.join v m m') (v.ap a') r

theorem drawHere (p : Fin n) (M : ROM.Machine n) (z : Word)
    (plan : Complete M (Contract.input p z,none) d) : Staged (atInput p M z) d := by
  obtain ⟨t,h,v⟩ := Subtree.startHere p M z
  have g : From p M (Contract.input p z,none) t := ⟨t,.nil _,v⟩
  obtain ⟨a,f,k,l,u,b⟩ := stageHere plan g
  let r := Subtree.extra (channel (file p M) z)
  exact ⟨_,_,h.trans (Free.under k (Free.same r)),l.extra r,Gate.tail u l r,b.extend r⟩


end Fixed50.LastClock

#print axioms Fixed50.LastClock.stageHere
#print axioms Fixed50.LastClock.drawHere
