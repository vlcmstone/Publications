import RelayPassage

/- The active prefix has no opened long tag. The suffix contains
   the two detached journals. A dormant field can develop arbitrarily. -/
namespace Relay.SignalPath
open Bare Bare.Tree Free Contract
open Growth (LargePath)
open Blocks (Version)
open Placement (Initial)
open Look (scan arms)
open Search (Bits)
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
variable {v : Version} {a b d x y z t : Tree} {i j k : Nat} {s r l : List Tree}
  {p q w ids : List Nat} {out : Bits}

def Front (v : Version) (x : Tree) (r : List Tree) (ids : List Nat) (out : Bits) :=
  Initial v x ∧ Markers.safe (chain x r) ∧ Clean.Good (chain x r) ∧
  Detach.Both r ids out ∧ 8∉ids

theorem plain (g : Initial v x) : Markers.plain x := by
  cases x with
  | S => trivial
  | app a b => exact fun i e => g.2.2.2 i e

theorem unseen (g : Initial v x) (h : Markers.safe x) (f : Rel (args x []) (args y [])) :
    scan y=([],none) := by
  induction x generalizing y with
  | S =>
    have w := Cone.rebuildPath f
    rw [Shield.fixed w];rfl
  | app x a ih _ =>
    obtain ⟨_,_,rfl,u,d⟩ := split (x:=x) (l:=[a]) f
    cases d with
    | cons k p =>
      cases p
      rw [Look.cons]
      simp only [chain,List.foldl_nil]
      rw [Look.clear _ (Markers.forever k h.2.1 (plain (v:=v) g.2.1))]
      exact ih g.1 h.1 u

theorem hide (g : Front v x l ids out) (d : Growth.broad 2 (chain x l))
    (f : Rel (args (chain x l) []) (args y [])) : Hidden ids y := by
  obtain ⟨z,t,rfl,k,m⟩ := split f
  have a := unseen g.1 (Detach.under l g.2.1) k
  have b := Fibre.readTail g.2.2.2.1.1 g.2.2.2.2 m z
  have r : ¬Beacon.On (chain z t) := fun h =>
    Clean.notDup d (Clean.covered g.2.2.1.2 ((Beacon.transport f 2).mpr h))
  exact ⟨by simp [b,a],by simp [b,a,arms],r⟩

theorem noNews (g : Front v x l ids out) (d : Veil.Steps i x y) :
    Tour ids ids (chain x l) (chain y l) ∧ Front v y l ids out := by
  induction d with
  | nil => exact ⟨.nil _ _,g⟩
  | @go x y z n a b c _ ih =>
    obtain ⟨e,z,_⟩ := Growth.delta a l
    have d : Growth.broad 2 (chain x l) := by unfold Growth.broad; rw [z];exact b
    have m := c.initial (Detach.under l g.2.1) g.1
    have step := Markers.closed (headStep e) g.2.1
    have h := (Clean.advance g.2.2.1 e d).1
    obtain ⟨t,f⟩ := ih ⟨m,step,h,g.2.2.2⟩
    exact ⟨.go e (List.prefix_refl _) (fun _ k => hide g d k) t,f⟩

theorem serve (g : Front v x l ids out) (h : Veil.Moves i x y) :
    ∃ r, Tour ids ids (chain x l) (chain y r) ∧ Front v y r ids out := by
  obtain ⟨r,k,f⟩ := h
  obtain ⟨t,j⟩ := noNews g f
  rw [Growth.cat] at t
  refine ⟨_,t,Veil.under r j.1,?_,?_,?_,j.2.2.2.2⟩
  · rw [← Growth.cat];exact j.2.1
  · rw [← Growth.cat];exact j.2.2.1
  · have x := j.2.1
    rw [Growth.cat] at x
    exact Debris.surround k (fun z k => Debris.fields x z (List.mem_append.mpr (.inl k))) j.2.2.2.1

#print axioms Relay.SignalPath.unseen
#print axioms Relay.SignalPath.hide
#print axioms Relay.SignalPath.noNews
#print axioms Relay.SignalPath.serve
end Relay.SignalPath
