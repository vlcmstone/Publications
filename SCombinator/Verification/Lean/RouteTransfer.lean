import RouteCount
import Cofinal
import SharedLinear

namespace RouteTransfer
open Bare Bare.Tree OutputGuard Free Contract Beacon Interfaces BareEvent
open RouteCount BinaryCount PersistentCone

/-- Precisely the obligation on the compiled controller and data before the
    two-argument wrapper. It includes the infinite, active, clean prefix case. -/
def Sim (p : Tree) (w : List Bool) (R : List Bool → Prop) :=
  BinaryLift.Source (BinaryShell.core p (chain (plug suffix (cap p)) w)) R

theorem full (p : Tree) (w : List Bool) (R : List Bool → Prop) (y : List Bool)
    (ctrl : SizeH.nodes p = 1583225) (src : Sim p w R) :
 let u := RouteCount.seed p w
 SizeH.nodes u = 3197733 + 15168*w.length ∧
 (R y ↔ Answer orbit u y) ∧ (R y ↔ Answer LeftmostH.iter u y) ∧
 (R y ↔ ∃ t, Path u t ∧ On t ∧ stream t = y) ∧
 (∀ t z, Path u t → On t → Path t z → On z ∧ stream z = stream t ∧ R (stream t)) ∧
 (∀ f : Nat → Tree, f 0 = u → (Fair f ∨
    ((∀ i, Path (f i) (f (i+1))) ∧ Cofinal Path u f)) →
    (R y ↔ ∃ j, ∀ k, j ≤ k → On (f k) ∧ stream (f k) = y)) ∧
 (R y ↔ ∃ j, ∀ k, j ≤ k → On (rounds u k) ∧ stream (rounds u k) = y) ∧
 (∀ a, Path u a → (flat a ↔ fast a = true) ∧ (flat a → On a)) ∧
 (∀ a b c, Path u a → flat a → H a = some b → Path b c → ¬ flat c) ∧
 (R y ↔ ∃ i t, orbit u i = some t ∧ LeftmostH.iter u i = some t ∧
   flat t ∧ On t ∧ stream t = y ∧
   (∀ j, j<i → ∀ v, (orbit u j = some v ∨ LeftmostH.iter u j = some v) → ¬ On v) ∧
   (∀ j v, (orbit u j = some v ∨ LeftmostH.iter u j = some v) → flat v → i=j ∧ t=v)) := by
 intro u
 have a : BinaryLift.Source u R := BinaryLift.lift src
 obtain ⟨h,l,e,d⟩ := BinaryLift.functional a y
 refine ⟨exactSize p w ctrl,h,l,e,d,?_,BinaryLift.parallel a y,BinaryLift.first a y⟩
 rintro f b (g|⟨g,k⟩)
 · exact BinaryLift.eventual a y f b g
 · exact PersistentCone.eventual (BinaryLift.cert a) y f b g k

theorem machine (p : Tree) (w : List Bool) (R : List Bool → Prop) (y : List Bool)
    (src : Sim p w R) :
    R y ↔ ∃ i u v, SharedDAG.start (RouteCount.seed p w) = some u ∧
      SharedDAG.run u i = some v ∧ SharedDAG.accept v = true ∧ SharedDAG.output v = y := by
  have a : BinaryLift.Source (RouteCount.seed p w) R := BinaryLift.lift src
  rw [(BinaryLift.functional a y).1]
  constructor
  · rintro ⟨i,t,e,h,g⟩
    obtain ⟨u,v,_,f,z,_,_,_,_,_,_,_,j,k⟩ := SharedDAG.linear e
    exact ⟨i,u,v,f,z,j.mpr h,k.trans ((exactRead _).symm.trans g)⟩
  · rintro ⟨i,u,v,b,g,h,k⟩
    obtain ⟨u',z,p',_⟩ := SharedDAG.init (RouteCount.seed p w)
    rw [b] at z
    cases z
    obtain ⟨t,e,q⟩ := SharedDAG.reverse p' g
    exact ⟨i,t,e,(SharedDAG.observed q).mp h,(exactRead _).trans ((SharedDAG.decoded q).symm.trans k)⟩
#print axioms full
#print axioms machine
end RouteTransfer
