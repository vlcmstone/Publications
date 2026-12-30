import RouteLink
namespace Zero
open Bare Bare.Tree OutputGuard Free Contract Beacon BareEvent
open RouteSerial (Bits serialize)
open Tape (TM stops)
variable {n : Nat}
/-- Existence of a genuine head contraction with equal unfolded sizes. -/
def Event (u : Tree) := ∃ i t, orbit u i = some t ∧ flat t
def Halts (M : TM n) (p : Fin n) (x : Bits) :=
  stops M (input p (ReadoutH.frame x))
theorem halt (M : TM n) (p : Fin n) (x : Bits) :
    Halts M p x ↔ ∃ y, RouteCPU.source M p x y := by
  constructor
  · rintro ⟨i,g⟩
    exact ⟨_,i,g,rfl⟩
  · rintro ⟨_,i,g,_⟩
    exact ⟨i,g⟩

theorem beacon (M : TM n) (p : Fin n) (x : Bits) :
    Halts M p x ↔ Event (Beacon.seed M p x) := by
  rw [halt]
  constructor
  · rintro ⟨w,a⟩
    obtain ⟨i,t,g,_,h,_⟩ := (BeaconOnce.unified M p x w).2.2.mp a
    exact ⟨i,t,g,h⟩
  · rintro ⟨i,t,g,h⟩
    have a := ((BeaconOnce.unified M p x []).1 _ (path g)).2 h
    exact ⟨_,(Beacon.persist (Beacon.certified M p x) (path g) a (.nil _)).2.2⟩
theorem route (h : RouteLink.Routing) (M : TM n) (p : Fin n) (x : Bits) :
    Halts M p x ↔ Event (RouteLines.seed (serialize M p x)) := by
  have v := BinaryLift.lift (RouteLink.simulate h M p x)
  rw [halt]
  constructor
  · rintro ⟨w,a⟩
    obtain ⟨i,t,g,_,f,_⟩ := (BinaryLift.first v w).2.2.mp a
    exact ⟨i,t,g,f⟩
  · rintro ⟨i,t,g,f⟩
    have a := ((BinaryLift.first v []).1 _ (path g)).2 f
    exact ⟨_,(Beacon.persist (BinaryLift.cert v) (path g) a (.nil _)).2.2⟩

structure Program where
  n : Nat
  M : TM n
  p : Fin n
def runs (m : Program) := Halts m.M m.p
def self (enc : Program → Bits) (m : Program) := Beacon.seed m.M m.p (enc m)

/-- Even the complement of the diagonal pullback is not semidecidable
    by a source machine. No premise about the encoding is needed here. -/
theorem diagonal (enc : Program → Bits) :
   ¬∃ D : Program, ∀ m, runs D (enc m) ↔ ¬ Event (self enc m) := by
  rintro ⟨D,g⟩
  have a : runs D (enc D) ↔ Event (self enc D) := beacon _ _ _
  have f : ¬runs D (enc D) := fun h => (g D).mp h (a.mp h)
  exact f ((g D).mpr (fun k => f (a.mpr k)))

/-- Minimal closure requirement for a chosen notion of decidable predicate. -/
theorem undecidable (decides : (Tree → Prop) → Prop) (enc : Program → Bits)
    (pull : ∀ P, decides P → ∃ D : Program, ∀ m, runs D (enc m) ↔ ¬ P (self enc m)) :
    ¬ decides Event := fun d => diagonal enc (pull Event d)
#print axioms beacon
#print axioms route
#print axioms diagonal
#print axioms undecidable
end Zero
