import RelayOccurrenceArm
import RelayAncestry

/- Forget the extra projection data without changing any tree. This
   allows the established arity theorem to be used on each fresh arm. -/
/- Specialization of RelayRadiusErase to Tagged.Window.
   The restart now requires the actual old anchor of the marked orbit. -/
namespace Relay.Occurrence
open Fresh (Level atLevel Develop Rim Cut cutSteps firstCut crossing)
open Bare Bare.Tree Free
open Canopy (packet Done)
open Service (duo Laws)
open Blocks (Version)
open Fibre (Live)
open Search (Bits)
open Look (scan arms spot)
open Contract (chain)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u w : Bits} {ids : List Nat} {x y z a b : Tree} {i : Bool}
  {t d : Level} {br : Bool → Tree} {l r : List Tree}

theorem Runs.old (h : Runs x y) : Veil.Runs x y := by
  obtain ⟨_,e⟩ := h
  exact ⟨_,e.veil⟩

theorem Pass.old {j : Stacks.Side} (h : Pass j x y) : Veil.Pass j x y := by
  cases j
  · exact ⟨fun _ a => (h.1 _ a).old,fun _ _ b a => (h.2 _ _ b a).old⟩
  · exact ⟨fun _ a => (h.1 _ a).old,fun _ a => (h.2 _ a).old⟩

theorem Stack.old {j : Stacks.Side} (h : Stack j x l y) : Veil.Stack j x l y := by
  induction h with
  | nil a b => exact .nil a b.old
  | cons a b _ d ih => exact .cons a b ih d.old

theorem At.old {s : Rows.State} {prev : List Rows.Row} (h : At v prev s ids t) :
    SignalPath.At v prev s ids (atLevel t) := by
  obtain ⟨z,l,⟨r,a,b,j⟩,f,rfl⟩ := h
  exact ⟨z,l,⟨r,a,b,j.old⟩,f,rfl⟩

theorem Node.old (h : Node v p M u c ids t) :
    SignalPath.Node v p M u c ids (atLevel t) := by
  obtain ⟨a,r,g⟩ := h
  exact ⟨a,r,g.old⟩

theorem Arm.old (h : Arm v p M u c i t) :
    SignalPath.Arm v p M u c i (atLevel t) := by
  unfold Arm at h
  unfold SignalPath.Arm
  cases g : M i c.q c.a with
  | none => rw [g] at h; obtain ⟨_,e,k⟩ := h;exact ⟨_,e.tour,k⟩
  | some z =>
    obtain ⟨_,_,_⟩ := z
    rw [g] at h
    obtain ⟨_,e,k⟩ := h
    exact ⟨_,e.tour,k.old⟩

theorem Arm.live (law : Laws v) (h : Arm v p M u c i (x,[])) : Live x :=
  SignalPath.armLive law h.old

#print axioms Relay.Occurrence.Stack.old
#print axioms Relay.Occurrence.At.old
#print axioms Relay.Occurrence.Node.old
#print axioms Relay.Occurrence.Arm.old
#print axioms Relay.Occurrence.Arm.live
end Relay.Occurrence
