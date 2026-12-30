import F50FastMinimum
import F50CellMinimum
import F50SameAnswer

/- Both minimized presentations are tested on precisely the same
   measured prefix. The equivalence only asks that some such prefix
   validates. First validation is nevertheless simultaneous. -/
namespace Fixed50.ExactDecoders
open Bare Relay
open Nat.Partrec (Code)
open Fixed50.Index (frame interpreter applyCode)
open Fixed50.AlarmMealy (run)
open Fixed50.Measured (Record)
open Fixed50.SameAnswer (MatchAt)
open Fixed50.Result (tree)
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

def early (w : Word) := run FastPhase.reader 0 w
def complete (w : Word) := run CellAdapter.table (CellAdapter.idOf CellAdapter.start) w
def Joint (a : Tree) (y : Word) :=
  ∃ w t, Record a w t ∧ early w=Character.output y ∧
    complete w=Character.output y ∧ Observable.read t=some y

variable {a t : Tree} {w y : Word} {r : Part Word}

theorem point (h : MatchAt a r) (u : Record a w t) :
    Observable.read t=Character.decode (early w) ∧
    Observable.read t=Character.decode (complete w) := by
  obtain ⟨p,d⟩ := Measured.exactRecord u
  rw [Observable.parities h.live] at d
  have g := h.agreement w.length
  rw [Observable.atTime p,d,Observable.decodeBits,CellStream.decode] at g
  rw [early,complete,FastPhase.exactMinimum.1,CellAdapter.reference]
  exact g

theorem simultaneous (h : MatchAt a r) (u : Record a w t) :
    (early w=Character.output y ↔ Observable.read t=some y) ∧
    (complete w=Character.output y ↔ Observable.read t=some y) := by
  obtain ⟨b,c⟩ := point h u
  exact ⟨by rw [b,Character.checked],by rw [c,Character.checked]⟩

theorem sees (h : MatchAt a r) : Joint a y ↔ Measured.Sees a y := by
  constructor
  · rintro ⟨b,s,u,e,_⟩
    exact ⟨b,s,u,(FastPhase.reference b).symm.trans e⟩
  · rintro ⟨b,s,u,e⟩
    have d : early b=Character.output y := (FastPhase.reference b).trans e
    obtain ⟨g,f⟩ := simultaneous (y:=y) h u
    exact ⟨b,s,u,d,f.mpr (g.mp d),g.mp d⟩

theorem first (h : MatchAt a r) (e : y ∈ r) :
    ∃! j, Observable.Event a y j ∧
      ∃ t, Record a (Observable.bits a j) t ∧ Observable.read t=some y ∧
        early (Observable.bits a j)=Character.output y ∧
        complete (Observable.bits a j)=Character.output y := by
  obtain ⟨j,⟨_,v⟩,_⟩ := (h.firstDate y).mp e
  obtain ⟨t,z⟩ := Measured.upto a j
  have p := (Measured.exactRecord z).1
  obtain ⟨_,_,_,_,_,_,_,l,_⟩ := h.live j
  rw [l] at p
  rw [Observable.parities h.live] at z
  have eq := (v.2.1 j (Nat.le_refl j)).1
  rw [Observable.atTime p] at eq
  obtain ⟨b,c⟩ := simultaneous (y:=y) h z
  refine ⟨j,⟨v,t,z,eq,b.mpr eq,c.mpr eq⟩,?_⟩
  rintro i ⟨k,_⟩
  exact (v.2.2.1 i).mp ((k.2.2.1 i).mpr rfl)

theorem fixed :
    ∃ (n : Nat) (T : Tape.TM n) (q : Fin n),
      let p := file q (Blocks.twin T)
      WordRoot.Program q T interpreter ∧
      Primrec₂ (fun c x => Syntax.code (tree p (frame c x))) ∧
      (∀ c x, MatchAt (tree p (frame c x)) (applyCode c x)) ∧
      ∀ f : Word →. Word, Partrec f ↔ ∃ c : Code, ∀ x y, y ∈ f x ↔
        Joint (tree p (frame c x)) y := by
  obtain ⟨n,T,q,s,g,d,_⟩ := SameAnswer.fixed
  let p := file q (Blocks.twin T)
  refine ⟨n,T,q,s,g,d,?_⟩
  intro f
  constructor
  · intro h
    obtain ⟨c,e⟩ := (Index.allPrograms f).mp h
    refine ⟨c,fun x y => ?_⟩
    rw [sees (d c x),← Measured.graph,(d c x).early,← Index.evalAt,e x]
  · rintro ⟨c,h⟩
    exact WordRoot.reverse (p:=p) (c:=c)
      (fun x y => (h x y).trans (sees (d c x)))

end

#print axioms Fixed50.ExactDecoders.point
#print axioms Fixed50.ExactDecoders.simultaneous
#print axioms Fixed50.ExactDecoders.sees
#print axioms Fixed50.ExactDecoders.first
#print axioms Fixed50.ExactDecoders.fixed
end Fixed50.ExactDecoders
