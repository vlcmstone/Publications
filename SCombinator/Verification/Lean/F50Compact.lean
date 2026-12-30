import F50ExactDecoders
import F50Single

/- Each compact transducer separately gets only the parity word.
   No structural acceptance test occurs in its observation relation. -/
namespace Fixed50.Compact
open Bare Relay
open Nat.Partrec (Code)
open Fixed50.Index (applyCode frame)
open Fixed50.ExactDecoders (early complete)
open Fixed50.Measured (Record)
open Fixed50.SameAnswer (MatchAt)
open Fixed50.Result (tree)
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192

abbrev Device := Word → List Nat
def Chosen (d : Device) : Prop := d=early ∨ d=complete

def Reports (d : Device) (a : Tree) (y : Word) : Prop :=
  ∃ w t, Record a w t ∧ d w=Character.output y

variable {a t : Tree} {d : Device} {r : Part Word} {w y : Word}

theorem point (h : MatchAt a r) (s : Chosen d) (u : Record a w t) :
    (d w=Character.output y ↔ Nine.reply t=some y) := by
  rw [Single.concrete]
  obtain ⟨b,c⟩ := ExactDecoders.simultaneous (y:=y) h u
  rcases s with rfl|rfl
  · exact b
  · exact c

theorem same (h : MatchAt a r) (s : Chosen d) :
    Reports d a y ↔ Measured.Sees a y := by
  have eq (b : Word) (v : Tree) (u : Record a b v) :
      d b=Character.output y ↔ Observable.run Observable.initial b=Character.output y := by
    have e := (point (y:=y) h s u).trans
      (point (y:=y) h (d:=early) (Or.inl rfl) u).symm
    rw [early,FastPhase.reference] at e
    exact e
  constructor
  · rintro ⟨b,v,u,g⟩
    exact ⟨b,v,u,(eq b v u).mp g⟩
  · rintro ⟨b,v,u,g⟩
    exact ⟨b,v,u,(eq b v u).mpr g⟩

theorem reads (h : MatchAt a r) (s : Chosen d) : y ∈ r ↔ Reports d a y := by
  rw [same h s,← Measured.graph,h.early]

def AtDate (d : Device) (a : Tree) (y : Word) (j : Nat) :=
  Observable.Event a y j ∧
  ∀ (b : Word) (v : Tree), Record a b v →
    (d b=Character.output y ↔ j≤b.length)

theorem date (h : MatchAt a r) (e : y ∈ r) :
    ∃! j, AtDate early a y j ∧ AtDate complete a y j := by
  obtain ⟨j,⟨_,v⟩,_⟩ := (h.firstDate y).mp e
  have row {k : Device} (c : Chosen k) : AtDate k a y j := by
    refine ⟨v,?_⟩
    intro b t u
    rw [point h c u, Single.concrete,← Observable.atTime (Measured.exactRecord u).1]
    constructor
    · intro yes
      by_contra miss
      have off := (v.1 b.length (Nat.lt_of_not_ge miss)).1
      rw [off] at yes
      contradiction
    · intro le
      exact (v.2.1 b.length le).1
  refine ⟨j,⟨row (Or.inl rfl),row (Or.inr rfl)⟩,?_⟩
  rintro i ⟨⟨k,_⟩,_⟩
  exact (v.2.2.1 i).mp ((k.2.2.1 i).mpr rfl)

theorem universal {p : Word}
    (h : ∀ c x, MatchAt (tree p (frame c x)) (applyCode c x)) (f : Word →. Word)
    (s : Chosen d) :
    Partrec f ↔ ∃ c : Code, ∀ x y, y ∈ f x ↔ Reports d (tree p (frame c x)) y := by
  constructor
  · intro hrec
    obtain ⟨c,e⟩ := (Index.allPrograms f).mp hrec
    refine ⟨c,fun x y => ?_⟩
    rw [← reads (h c x) s,← Index.evalAt,e x]
  · rintro ⟨c,g⟩
    exact WordRoot.reverse (p:=p) (c:=c)
      (fun x y => (g x y).trans (same (h c x) s))

end
#print axioms Fixed50.Compact.point
#print axioms Fixed50.Compact.same
#print axioms Fixed50.Compact.reads
#print axioms Fixed50.Compact.date
#print axioms Fixed50.Compact.universal
end Fixed50.Compact
