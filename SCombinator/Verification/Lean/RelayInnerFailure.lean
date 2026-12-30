import RelayMaximal
import RelayFocus
import RelayOneEdge

/- A single infinite sequence witnesses failure at every round count.
   At length one, both source addresses always have labels. -/
namespace Relay.InnerAudit
open Bare Bare.Tree Free
open LeftmostH (Step ar)
open BeaconInner (rounds Busy infinite moving)
open Inner (pi)
open Blocks (Version)
open Placement (Initial)
open Fibre (Blank)
open _root_.Relay.Preserve (Rigid)
open Search (Bits)
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {v : Version} {x y z a b d t : Tree} {i j : Nat}

open Forest (seed observe)
open Focus (W)
variable {n : Nat} {p : Fin n} {M : ROM.Machine n} {w s : Bits}

theorem blind (v : Version) (p : Fin n) (M : ROM.Machine n) (w : Bits) (j : Nat) :
    let x := rounds (seed v p M w) j
    Through j (seed v p M w) x ∧ Wave x (Inner.round x) ∧ (∃ t, Step x t) ∧
    ¬Beacon.On x ∧ W n x=observe n x ∧ ∀ s : Bits, s≠[] → observe n x s=none := by
  intro x
  have g : Through j (seed v p M w) x := count _ _
  have f : Path (seed v p M w) x := g.path
  have u : Plain x := noTag v _ _ j
  obtain ⟨k,d⟩ := avoids v (Cycle.image p M (Blocks.trailer p)) w j
  have keep : Early.Kept v x := ⟨Markers.Guard.physical v _ _ f,
    Birth.map (Origin.physical v _ _ f) (fun _ _ _ => trivial)⟩
  have b := Early.global (Canopy.certified v) p M (Blocks.trailer p) w
  obtain ⟨y,h⟩ := (b.1 _ f).1
  have q : Early.Patch x x := .still h (u.refuse keep h)
  refine ⟨g,innermost.wave _,?_,k,Focus.equal f q,?_⟩
  · by_contra e
    apply d
    rw [← clean_iff,inactive]
    exact fun _ j => e ⟨_,j⟩
  · intro s e
    rw [Fibre.knows v p M w f]
    cases s with
    | nil => contradiction
    | cons => rw [Look.walk,u.scan];rfl

def Covers (read : Tree → Bits → Option (Look.Label n)) (x : Tree) (s : Bits) :=
  ∃ k, ∀ j ≥ k, ∀ y, Through j x y → (read y s).isSome=true

theorem defeats (v : Version) (p : Fin n) (M : ROM.Machine n) (w : Bits)
    (s : Bits) (h : s≠[]) :
    ¬ Covers (observe n) (seed v p M w) s ∧ ¬ Covers (W n) (seed v p M w) s := by
  constructor <;> rintro ⟨k,f⟩ <;>
    obtain ⟨t,_,_,_,a,b⟩ := blind v p M w k <;>
    have e := f _ (le_refl _) _ t
  · rw [b s h] at e;contradiction
  · rw [a,b s h] at e;contradiction

theorem child (v : Version) (p : Fin n) (M : ROM.Machine n) (w : Bits) (i : Bool) :
    Forest.source M [i] (Contract.input p w)=some (Report.action M i (Contract.input p w)) ∧
    ¬ Covers (observe n) (seed v p M w) [i] ∧ ¬ Covers (W n) (seed v p M w) [i] :=
  ⟨Report.child (s:=[]) rfl i, defeats v p M w [i] (by simp)⟩

theorem contrast (v : Version) (p : Fin n) (T : Tape.TM n) (w e : Bits)
    (g : LogProof.Result T (Contract.input p w) e) :
    let x := Compile.machine v (Compile.rom T p) w
    (∃ k, ∀ j ≥ k, Beacon.On (Beacon.rounds x j) ∧ Interfaces.stream (Beacon.rounds x j)=e) ∧
    ∀ k, ∃ y, Through k x y ∧ ¬Beacon.On y := by
  intro x
  have h := Root.graph (Certificate.reads v) T p w e
  refine ⟨h.2.2.2.2.2.2.2.2.mp g,?_⟩
  intro k
  exact ⟨_,count _ k,(avoids v _ _ k).1⟩

#print axioms Relay.InnerAudit.blind
#print axioms Relay.InnerAudit.defeats
#print axioms Relay.InnerAudit.child
#print axioms Relay.InnerAudit.contrast
end Relay.InnerAudit
