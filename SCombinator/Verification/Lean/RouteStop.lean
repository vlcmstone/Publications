import RouteTheorem
import Zero
namespace RouteTheorem
open Bare Bare.Tree OutputGuard Free Contract Beacon BareEvent
open RouteSerial (Bits serialize)
open LeftmostH (iter)
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000
variable {n : Nat}
def compile (M : Tape.TM n) (p : Fin n) (x : Bits) := RouteLines.seed (serialize M p x)
theorem zero (M : Tape.TM n) (p : Fin n) (x : Bits) :
   Tape.stops M (Contract.input p (ReadoutH.frame x)) ↔
    ∃ i a b, orbit (compile M p x) i = some a ∧ H a = some b ∧ SizeH.nodes b = SizeH.nodes a := by
  rw [show (∃ i a b, orbit (compile M p x) i = some a ∧ H a = some b ∧ SizeH.nodes b = SizeH.nodes a) ↔
      Zero.Event (compile M p x) from by
    constructor
    · rintro ⟨i,a,b,h,g⟩; exact ⟨i,a,h,b,g⟩
    · rintro ⟨i,a,h,b,g⟩; exact ⟨i,a,b,h,g⟩]
  exact Zero.route routing M p x

theorem earlier {u b : Tree} {i j : Nat} (h : orbit u j = some b) (l : i ≤ j) :
    ∃ a, orbit u i = some a ∧ iter u i = some a := by
  suffices ∃ a, orbit u i = some a by
    obtain ⟨a,g⟩ := this
    rcases LeftmostH.sync u i with e|⟨e,_⟩
    · exact ⟨a,g,e.symm.trans g⟩
    · rw [e] at g; contradiction
  induction j generalizing b with
  | zero => rw [show i=0 by omega]; exact ⟨b,h⟩
  | succ j ih =>
    by_cases q : i=j+1
    · exact ⟨b,q.symm ▸ h⟩
    rw [orbit] at h
    cases t : orbit u j with
    | none => rw [t] at h; contradiction
    | some a => exact ih t (by omega)

theorem divergence (M : Tape.TM n) (p : Fin n) (x : Bits)
    (bad : ¬Tape.stops M (Contract.input p (ReadoutH.frame x))) :
   let u := compile M p x
   (∀ i, ∃ t, orbit u i = some t ∧ iter u i = some t) ∧
   (∀ t, Path u t → ¬ On t ∧ ¬ flat t) := by
  intro u
  have v := BinaryLift.lift (RouteLink.simulate routing M p x)
  have no := mt (Zero.halt M p x).mpr bad
  constructor
  · intro i
    obtain ⟨j,b,l,t,g⟩ := v.divergence no i
    exact earlier ((LeftmostH.atTime _ _ _ g).mpr t.base.endAt) (Nat.le_of_lt l)
  · intro t h
    have q : ¬On t := fun k => no ⟨_,(persist (BinaryLift.cert v) h k (.nil _)).2.2⟩
    exact ⟨q,fun g => q (((BinaryLift.first v []).1 _ h).2 g)⟩

theorem exactWords (M : Tape.TM n) (p : Fin n) (x y : Bits) :
    RouteCPU.source M p x y ↔ RouteLines.result (serialize M p x) y := by
  refine ⟨fun h => RouteLink.word routing (RouteCPU.forward h),?_⟩
  intro h
  exact (full M p x y).2.1.mpr (RouteLines.finite h).1.1

theorem diagonal (enc : Zero.Program → Bits) :
   ¬∃ D : Zero.Program, ∀ m : Zero.Program, Zero.runs D (enc m) ↔
     ¬ Zero.Event (compile m.M m.p (enc m)) := by
  rintro ⟨D,g⟩
  have a : Zero.runs D (enc D) ↔ Zero.Event (compile D.M D.p (enc D)) :=
    Zero.route routing _ _ _
  have f : ¬Zero.runs D (enc D) := fun h => (g D).mp h (a.mp h)
  exact f ((g D).mpr (fun k => f (a.mpr k)))
#print axioms zero
#print axioms divergence
#print axioms exactWords
#print axioms diagonal
end RouteTheorem
