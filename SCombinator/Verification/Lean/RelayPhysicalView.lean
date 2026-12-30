import RelayFiniteView
import RelayParallel

/- Both versions use the very same table-free observer. Quantification
   is over all finite paths from the original seed, including path zero. -/
namespace Relay.Report
open Bare Bare.Tree Free
open Blocks (Version)
open Search (Bits)
open Look (Label)
open Forest (seed observe Mask Request Includes)
open LeftmostH (Step)
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u w : Bits} {x y z a b : Tree} {i : Bool}
  {s r : Bits} {e : Label n} {P Q : Mask}

def domain (n : Nat) (x : Tree) : Mask := fun s => (observe n x s).isSome

theorem sound (h : Path (seed v p M w) x) (g : observe n x s=some e) :
    Forest.source M s (Contract.input p w)=some e ∧ ∀ y, Path x y → observe n y s=some e := by
  rw [Fibre.knows v p M w h] at g
  have f {t : Tree} (k : Path x t) := SignalPath.whole (Canopy.certified v) p M (Blocks.trailer p) w h k g
  refine ⟨(f (.nil _)).1,?_⟩
  intro y k
  rw [Fibre.knows v p M w (h.trans k)]
  exact (f k).2

theorem member : domain n x s=true ↔ ∃ e, observe n x s=some e :=
  Option.isSome_iff_exists

theorem rooted (h : Path (seed v p M w) x) :
    observe n x []=some (Contract.input p w,none) := by
  rw [Fibre.knows v p M w h];rfl

theorem finite (h : Path (seed v p M w) x) :
    Request (domain n x) ∧ Forest.Bound (domain n x) (Growth.leaves x) := by
  have b : Forest.Bound (domain n x) (Growth.leaves x) := by
    intro s f
    obtain ⟨_,u⟩ := member.mp f
    rw [Fibre.knows v p M w h] at u
    exact SignalPath.depth u
  refine ⟨⟨member.mpr ⟨_,rooted h⟩,?_,_,b⟩,b⟩
  intro a t e
  obtain ⟨_,u⟩ := member.mp e
  rw [Fibre.knows v p M w h] at u
  apply member.mpr
  simp only [Fibre.knows v p M w h]
  exact SignalPath.ancestors u

theorem mono (h : Path (seed v p M w) x) (k : Path x y) :
    Includes (domain n x) (domain n y) := by
  intro s f
  obtain ⟨e,g⟩ := member.mp f
  exact member.mpr ⟨e,(sound h g).2 _ k⟩

theorem exactAt (h : Path (seed v p M w) x) (s : Bits) :
    observe n x s=(bif domain n x s then Forest.source M s (Contract.input p w) else none) := by
  unfold domain
  cases t : observe n x s with
  | none => rfl
  | some e => exact (sound h t).1.symm

theorem graph (h : Path (seed v p M w) x) (s : Bits) (e : Label n) :
    Forest.source M s (Contract.input p w)=some e ↔ ∃ y, Path x y ∧ observe n y s=some e := by
  constructor
  · intro g
    obtain ⟨_,t,k⟩ := (Fibre.stableGraph h s _).mp g
    exact ⟨_,t,k _ (.nil _)⟩
  · rintro ⟨_,t,k⟩;exact (sound (h.trans t) k).1

theorem absent (h : Path (seed v p M w) x) (s : Bits) :
    Forest.source M s (Contract.input p w)=none ↔ ∀ y, Path x y → observe n y s=none := by
  constructor
  · intro g y k
    rw [exactAt (h.trans k),g];cases domain n y s <;> rfl
  · intro g
    cases t : Forest.source M s (Contract.input p w) with
    | none => rfl
    | some e =>
      obtain ⟨y,k,d⟩ := (graph h s e).mp t
      rw [g y k] at d;contradiction

#print axioms Relay.Report.sound
#print axioms Relay.Report.rooted
#print axioms Relay.Report.finite
#print axioms Relay.Report.mono
#print axioms Relay.Report.exactAt
#print axioms Relay.Report.graph
#print axioms Relay.Report.absent
end Relay.Report
