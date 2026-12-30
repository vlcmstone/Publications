import F50PulseReader
import F50WordRoot

/- The physical inclusion concerns every finite prefix. In particular
   there is no assumption of a last letter on a divergent run. -/
namespace Fixed50.PulseRoot
open Bare Relay Physical
open Relay.Envelope (Walk)
open Relay.Witness (sample)
open Fixed50.PulseReader (raw prefixes)
open Fixed50.Result (tree)
open Fixed50.Measured (Record)
open Fixed50.Index (interpreter frame applyCode)
open Nat.Partrec (Code)
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192

variable {n : Nat} {b : Word} {t : Tree}

theorem cover (q : Fin n) (M : ROM.Machine n) (z : Word) (i : Nat) :
    ∃ j o, i ≤ j ∧ Walk 0 0 (sample (atInput q M z) j) o := by
  have k := Frontier.entry Result.verified q M z
  by_cases e : ∃ w, LogProof.Result (M false) (Contract.input q z) w
  · obtain ⟨w,d⟩ := e
    obtain ⟨y,h⟩ := Frontier.finish Result.verified k ((Cycle.graph q M [] z w).mp d)
    obtain ⟨j,_,_,_,_,_,_,all⟩ := Coverage.release h
    exact ⟨j+i,_,by omega,all i⟩
  · obtain ⟨u,h,_⟩ := Cycle.productive q M [] z e i
    have r := Frontier.live Result.verified k h
    rw [Nat.zero_add] at r
    obtain ⟨j,o,l,⟨a,_⟩,_⟩ := Coverage.running r
    exact ⟨j,o,l,a⟩

theorem pointwise (q : Fin n) (M : ROM.Machine n) (z : Word) (i : Nat) :
    raw (sample (atInput q M z) i) = Numeric.observe (atInput q M z) i := by
  obtain ⟨j,o,r,d⟩ := cover q M z i
  have g := prefixes d i
  rw [Witness.cut,Nat.min_eq_right r] at g
  exact g

def read (w : Word) := Stream.strip 0 (Pace.pay (raw w))
def Sees (a : Tree) (y : Word) :=
  ∃ w t, Record a w t ∧ read w = Character.output y

theorem identical (q : Fin n) (M : ROM.Machine n) (z : Word)
    (h : Record (atInput q M z) b t) :
    read b=Observable.run Observable.initial b := by
  have e := pointwise q M z b.length
  unfold Numeric.observe at e
  rw [(Measured.exactRecord h).2] at e
  rw [Observable.online,Main.transduce,Capacity.fixed,read,e]

theorem same (q : Fin n) (M : ROM.Machine n) (x y : Word) :
    Sees (tree (file q M) x) y ↔ Measured.Sees (tree (file q M) x) y := by
  constructor
  · rintro ⟨w,t,h,g⟩
    exact ⟨w,t,h,(identical q M (Standard.input x) h).symm.trans g⟩
  · rintro ⟨w,t,h,g⟩
    exact ⟨w,t,h,(identical q M (Standard.input x) h).trans g⟩

theorem fixed :
    ∃ (n : Nat) (T : Tape.TM n) (q : Fin n),
      let p := file q (Blocks.twin T)
      WordRoot.Program q T interpreter ∧
      (∀ z w t, Record (tree p z) w t → read w = Observable.run Observable.initial w) ∧
      (∀ c x y, Sees (tree p (frame c x)) y ↔ y ∈ applyCode c x) ∧
      ∀ f : Word →. Word, Partrec f ↔ ∃ c : Code, ∀ x y, y ∈ f x ↔
        Sees (tree p (frame c x)) y := by
  obtain ⟨_,_,n,T,q,facts⟩ := WordRoot.fixed
  let M := Blocks.twin T
  let p := file q M
  obtain ⟨prog,_,answer,criterion⟩ := facts
  refine ⟨n,T,q,prog,fun z _ _ h => identical q M (Standard.input z) h,?_,?_⟩
  · intro c x y
    rw [same,← answer c x]
    exact (Measured.graph _ _).symm
  · intro f
    rw [criterion f]
    exact exists_congr fun c => forall_congr' fun x => forall_congr' fun y =>
      iff_congr Iff.rfl (same q M (frame c x) y).symm

end

#print axioms Fixed50.PulseRoot.cover
#print axioms Fixed50.PulseRoot.pointwise
#print axioms Fixed50.PulseRoot.identical
#print axioms Fixed50.PulseRoot.same
#print axioms Fixed50.PulseRoot.fixed
end Fixed50.PulseRoot
