import RelayVisible
import RelaySweep

/- Exact stable answers for both physical programs. Full development
   is a single explicit fair schedule, independent of all addresses. -/
namespace Relay.Fibre
open Bare Bare.Tree Free LeftmostH
open Contract (chain)
open Growth (LargePath)
open Blocks (Version)
open Search (Bits)
open Canopy (Shape Node Done Outcome)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {a b d x y z t : Tree} {k m : Nat} {s r : List Tree}
  {n : Nat} {p : Fin n} {v : Version} {M : ROM.Machine n} {u w : Bits} {c : Tape.Cfg n}
  {ids : List Nat} {i : Bool} {l q : Shape}

open Forest (observe seed)
theorem knows (v : Version) (p : Fin n) (M : ROM.Machine n) (w : Bits) {t : Tree}
    (f : Path (seed v p M w) t) (s : Bits) :
    observe n t s=Look.walk p s (Contract.input p w) t := by
  have h := Separation.physical v p M w f
  have b := Extract.physical v p M w t f
  unfold observe
  rw [h]
  change Look.read v n t s=_
  unfold Look.read
  rw [b]
  simp only [dite_eq_left p.isLt]

theorem permanent (v : Version) (p : Fin n) (M : ROM.Machine n) (w : Bits) :
    Settles (seed v p M w) (observe n) (fun s => Forest.source M s (Contract.input p w)) :=
  cover (Canopy.certified v) p M (Blocks.trailer p) w (observe n) (fun _ f => knows v p M w f)

theorem ready {P : Forest.Mask} {s : Bits} (g : Forest.Form v p M w P x)
    (e : P s=true) (d : Path x y) :
    observe n y s=Forest.source M s (Contract.input p w) := by
  obtain ⟨f,l,r,rfl,k⟩ := g
  rw [knows v p M w (f.trans d), after (Canopy.certified v) k (Markers.Guard.physical v _ _ f) d e,
    Forest.restrict,e]
  rfl

theorem physicalLive (v : Version) (p : Fin n) (M : ROM.Machine n) (w : Bits) :
    Live (seed v p M w) := by
  obtain ⟨_,f,_,_,_,_,rfl,h⟩ := Forest.reach v p M w (bound 0)
  exact ((stage (Canopy.certified v) h).extra _).up f

theorem stableGraph (f : Path (seed v p M w) x) (s : Bits) (label : Option (Look.Label n)) :
    Forest.source M s (Contract.input p w)=label ↔ ∃ y, Path x y ∧ ∀ z, Path y z → observe n z s=label :=
  persistent (permanent v p M w) f s label

theorem rounds (f : Path (seed v p M w) x) (k : Nat) :
    (∀ j, Beacon.Progress (Diamond.stages x j) (Diamond.stages x (j+1))) ∧
    ∃ j, ∀ i, j≤i → ∀ s : Bits, s.length≤k →
      observe n (Diamond.stages x i) s=Forest.source M s (Contract.input p w) :=
  ⟨Diamond.pays ((physicalLive v p M w).down f),
    eventual (permanent v p M w) k (f:=Diamond.stages x) f (Diamond.cofinal x)⟩

#print axioms Relay.Fibre.knows
#print axioms Relay.Fibre.permanent
#print axioms Relay.Fibre.ready
#print axioms Relay.Fibre.physicalLive
#print axioms Relay.Fibre.stableGraph
#print axioms Relay.Fibre.rounds
end Relay.Fibre
