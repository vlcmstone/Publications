import RelayArm

/- Simultaneous realizability at the cut, with the original suffix used
   once. This does not impose a scheduling convention on other reductions. -/
namespace Relay.Canopy
open Rows Service Bare Bare.Tree Compile
open Growth (LargePath)
open Blocks (Version)
open _root_.Relay.Cycle (scan config image)
open ROM (little rename)
open Search (Bits)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u : Bits} {ids : List Nat} {x y : Tree}

theorem scanStep (p s : Fin n) (r l data : Bits) :
    let a := scan p s r l data
    ∃ j, step (embed a)=some (j,before a) ∧ j∉marks ∧
      step (before a)=some (8,child (before a) false) := by
  intro a
  unfold a
  cases r with
  | nil => exact ⟨6,rfl,by decide,rfl⟩
  | cons b r =>
    cases b
    · exact ⟨6,rfl,by decide,rfl⟩
    · exact ⟨7,rfl,by decide,rfl⟩

theorem branch (law : Laws v) (g : Node v p M u c ids x) :
    ∃ (m : Nat) (br : Bool → Tree) (r : List Tree), 0<m ∧ LargePath 2 m x (duo (br false) (br true) r) ∧
      Detach.Both r (ids++[8]) [] ∧
      (∀ i, ∃ y, Free.Path (br i) y ∧ Outcome v p M u c i y) := by
  obtain ⟨_,⟨s,r,l,rfl,rfl⟩,k⟩ := g
  obtain ⟨j,h,q,d⟩ := scanStep p s r l (image p M u)
  obtain ⟨m,_,pos,f,w⟩ := Service.one law k h
  have eq : add ids j=ids := ite_eq_right q
  rw [eq] at w
  obtain ⟨a,_,_,b,br,tail,rfl,both,t⟩ := forkStep law w d rfl
  refine ⟨m+a,br,tail,by omega,Drive.comp f b,both,?_⟩
  intro i
  obtain ⟨_,_,_,q,h⟩ := t i
  obtain ⟨_,e,g⟩ := descend law s r l i h
  exact ⟨_,(Debris.reach q).trans e,g⟩

theorem both (law : Laws v) (g : Node v p M u c ids x) :
    ∃ a b r, Free.Path x (duo a b r) ∧ Detach.Both r (ids++[8]) [] ∧
      Outcome v p M u c false a ∧ Outcome v p M u c true b := by
  obtain ⟨_,br,r,_,f,h,k⟩ := branch law g
  obtain ⟨_,e,s⟩ := k false
  obtain ⟨_,d,t⟩ := k true
  exact ⟨_,_,_,(Debris.reach f).trans (Free.under (e.pair d) (Free.same r)),h,s,t⟩

theorem first (law : Laws v) (p : Fin n) (M : ROM.Machine n) (u w : Bits) :
    ∃ y, Free.Path (machine v (image p M u) w)
      (Contract.chain y (extra v (image p M u) w)) ∧ Node v p M u (Contract.input p w) [] y := by
  obtain ⟨_,h,g⟩ := launch law (image p M u) w
  exact ⟨_,h,_,Cycle.init p M u w,g⟩

#print axioms Relay.Canopy.scanStep
#print axioms Relay.Canopy.branch
#print axioms Relay.Canopy.both
#print axioms Relay.Canopy.first
end Relay.Canopy
