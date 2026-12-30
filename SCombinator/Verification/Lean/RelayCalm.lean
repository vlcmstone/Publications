import RelayAwait

/- The physical witnesses constructed before lookahead have no
   additional predicted children at the selected endpoints. -/
namespace Relay.Early
open Bare Bare.Tree Free
open Look (scan arms)
open Contract (chain)
open Service (duo Laws extra)
open Fibre (Live)
open Blocks (Version)
open SignalPath (Node)
open Search (Bits)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {v : Version} {x y z a b d t : Tree} {r l k : List Tree}
  {n : Nat} {p : Fin n} {M : ROM.Machine n} {i : Bool} {c : Tape.Cfg n}
  {u w : Bits} {ids js : List Nat} {P : Tree → Prop}

open Canopy (Shape Edge)
open Forest (Side Stage)
variable {L R : Shape}

theorem closeVisible (g : Promise P x) (t : arms (scan x).2=some (a,b))
    (l : P a → Patch a a) (r : P b → Patch b b) : Patch x x := by
  obtain ⟨_,m,h,k⟩ := g.2 x (.nil _) a b t
  have v := Patch.split g.1 (.stop (Ready.stop (.inr (.inl ⟨_,_,t⟩)))) m (l h) (r k)
  rw [← m.1] at v
  exact v

theorem calm (law : Laws v) (g : Side v p M u L c i x) (f : Child v p M u x) :
    Patch x x := by
  induction L generalizing c i x with
  | leaf => exact (wait law g).still (next law f)
  | fork L R ih jh =>
    rw [Side] at g
    unfold Edge at g
    split at g
    · exact (finalPoint g).still (next law f)
    · obtain ⟨_,_,t,a,b⟩ := Forest.shown g (Look.packet _ _ _ _)
      exact closeVisible (next law f) t (ih a) (jh b)

theorem paddedStage (law : Laws v) (g : Stage v p M u L R c ids x) (e : 8∉ids)
    (f : Promise (Child v p M u) y) (t : scan y=scan x) : Patch y y := by
  obtain ⟨a,b,k,h,j⟩ := Forest.shown g e
  rw [← t] at k
  exact closeVisible f k (calm law h) (calm law j)

#print axioms Relay.Early.closeVisible
#print axioms Relay.Early.calm
#print axioms Relay.Early.paddedStage
end Relay.Early
