import RelayShelter

/- The terminal head keeps reducing forever but never contributes a long
   marker. This also covers arbitrarily long developments after the answer. -/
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

open OutputGuard (J F)
def Blank : Tree → Prop
  | S => True
  | app a b => Blank a ∧ Blank b ∧ (∀ j, app a b ≠ Boot.key j)

theorem Blank.excludes (g : Blank x) : ∀ j, x ≠ Boot.key j := by
  cases x
  · intro j f;cases f
  · exact g.2.2
theorem Blank.plain (g : Blank x) : Markers.plain x := by
  cases x with
  | S => trivial
  | app a b =>
    intro i e
    subst a
    exact Blank.excludes g.1.2.1 i rfl
theorem Blank.scan (g : Blank x) : Look.scan x=([],none) := by
  induction x with
  | S => rfl
  | app a b ih _ =>
    rw [Look.clear b (Blank.plain g.2.1)]
    exact ih g.1

theorem neutral (h : Markers.safe x) (g : Blank x) (e : Step x y) : Blank y := by
  induction e with
  | here f p z =>
    by_cases v : z=S
    · subst z
      rcases h.2.2.1 rfl with u|u
      · simp [ar] at u
      · cases u; simp [Blank,Boot.key]
    · refine ⟨⟨g.1.1.2.1,g.2.1,?_⟩,⟨g.1.2.1,g.2.1,?_⟩,?_⟩
      · intro j k; cases k;contradiction
      · intro j k; cases k;contradiction
      · intro j k; cases k
  | left b e ih =>
    refine ⟨ih h.1 g.1,g.2.1,?_⟩
    intro j k
    exact (Boot.rigid j).2 _ (k ▸ Step.left b e)
  | right a e ih =>
    refine ⟨g.1,ih h.2.1 g.2.1,?_⟩
    intro j k
    exact (Boot.rigid j).2 _ (k ▸ Step.right a e)

theorem inert (h : Markers.safe x) (g : Blank x) (e : Path x y) : Blank y := by
  induction e with
  | nil => exact g
  | more d _ ih => exact ih (Markers.closed d h) (neutral h g d)

theorem never : Live J := by
  have aux (k : Nat) : ∃ t, Durable.Stage t [] ∧ orbit J k=some t := by
    induction k with
    | zero => exact ⟨J,.inr ⟨[],.nil,.inl rfl⟩,rfl⟩
    | succ k ih =>
      obtain ⟨v,f,g⟩ := ih
      obtain ⟨z,d,p⟩ := Durable.tick f
      exact ⟨_,p,by rw [orbit,g];exact d⟩
  intro k
  obtain ⟨_,_,p⟩ := aux k
  exact ⟨_,p⟩

theorem silent (e : Path J y) : Look.scan y=([],none) := by
  have h : Markers.safe J := by simp [J,OutputGuard.M,F,OutputGuard.T,Markers.safe,Boot.key,ar]
  have g : Blank J := by simp [J,OutputGuard.M,F,OutputGuard.T,Blank,Boot.key]
  exact (inert h g e).scan

theorem finish (h : Done v w x) (e : Path x y) :
    Look.scan y=([],none) ∧ Beacon.On y ∧ Interfaces.stream y=w := by
  refine ⟨?_,h.2 _ e⟩
  obtain ⟨⟨z,l,rfl,d⟩,_⟩ := h
  obtain ⟨j,r,rfl,p,q⟩ := separate (r:=Beacon.flag::Start.request z::l) never e
  cases q with
  | cons f q =>
    cases q with
    | cons g q =>
      obtain ⟨_,_,rfl,u,_⟩ := Shield.pair g
      rw [Look.cons,Look.cons,readTail d.1 (by simp) q,(Beacon.rigid f).mp rfl,Shield.fixed u]
      rw [Look.clear _ (by intro i e;cases e),Look.clear _ (by intro i e;cases e),silent p]
      rfl

#print axioms Relay.Fibre.neutral
#print axioms Relay.Fibre.inert
#print axioms Relay.Fibre.never
#print axioms Relay.Fibre.silent
#print axioms Relay.Fibre.finish
end Relay.Fibre
