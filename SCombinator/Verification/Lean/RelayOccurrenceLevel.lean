import RelayOccurrenceMachine
import RelayPrinting

/- A level records the active application and its precise external list.
   The same split of the spine is used at both ends of a composition. -/
/- Specialization of RelayRadiusLevel to Tagged.Window.
   The restart now requires the actual old anchor of the marked orbit. -/
namespace Relay.Occurrence
open Fresh (Level atLevel Develop Rim Cut cutSteps firstCut crossing)
open Bare Bare.Tree Free Contract
open SignalPath (Front Tour)
open Blocks (Version)
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {v : Version} {x y z f a b c : Tree} {i j : Nat}
  {l r : List Tree} {ids js ks : List Nat} {out : List Bool}

structure Trip (ids js : List Nat) (u w : Level) : Prop where
  tour : Tour ids js (atLevel u) (atLevel w)
  strict : Cut (atLevel u) (atLevel w)
  copy : Lift u w
  bound : Bound u w

variable {u w k : Level}
theorem Trip.old (h : Trip ids js u w) : Fresh.Trip ids js u w :=
  ⟨h.tour,h.strict,h.copy⟩

theorem Trip.refl (ids) (u) : Trip ids ids u u :=
  ⟨.nil _ _,.refl _,(fun _ g => ⟨_,.nil _,g⟩),⟨id,fun _ _ _ _ d => .inl d⟩⟩

theorem Trip.join (h : Trip ids js u w) (g : Trip js ks w k) : Trip ids ks u k := by
  have t := h.old.join g.old
  exact ⟨t.tour,t.strict,t.copy,h.bound.join g.bound g.copy⟩

theorem serve (g : Front v x l ids out) (h : Moves i x y) :
    ∃ r, Trip ids ids (x,l) (y,r) ∧ Front v y r ids out := by
  obtain ⟨r,k,f,d,e⟩ := h
  obtain ⟨t,j⟩ := SignalPath.noNews g f
  have m := cutSteps g f
  rw [Growth.cat] at t m
  refine ⟨r++l,⟨t,m,lift d l,bound e f l⟩,Veil.under r j.1,?_,?_,?_,j.2.2.2.2⟩
  · rw [← Growth.cat];exact j.2.1
  · rw [← Growth.cat];exact j.2.2.1
  · have x := j.2.1
    rw [Growth.cat] at x
    exact Debris.surround k (fun z k => Debris.fields x z (List.mem_append.mpr (.inl k))) j.2.2.2.1

theorem tagStep (d : Cut (chain (S ⊛ x ⊛ y ⊛ z) l) (chain (x ⊛ z) ((y ⊛ z)::l)))
    (h : Tour ids js (chain (S ⊛ x ⊛ y ⊛ z) l) (chain (x ⊛ z) ((y ⊛ z)::l))) :
    Trip ids js (S ⊛ x ⊛ y ⊛ z,l) (x ⊛ z,(y ⊛ z)::l) := by
  have e : H (S ⊛ x ⊛ y ⊛ z)=some ((x ⊛ z) ⊛ (y ⊛ z)) := rfl
  refine ⟨h,d,(Fresh.tagStep d h).copy,fun v => (v.extra [y ⊛ z]).up
    (.more (headStep e) (.nil _)),?_⟩
  exact Tagged.short (n:=1) (Growth.delta e l).1 (by decide)

#print axioms Relay.Occurrence.Trip.old
#print axioms Relay.Occurrence.Trip.join
#print axioms Relay.Occurrence.serve
#print axioms Relay.Occurrence.tagStep
end Relay.Occurrence
