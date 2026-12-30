import F50PatternWindow
import F50PulseRoot
import F50TranscriptEnd

/- Expose the substitution argument independently of the concrete entries
   of this controller. The proof does not require the reader to be fed
   phase or acceptance information. -/
namespace Fixed50.WindowProof
open Bare Relay Physical
open Nat.Partrec (Code)
open Relay.Envelope (Walk)
open Relay.Witness (sample)
open Fixed50.PulseReader (raw)
open Fixed50.PulseRoot (read Sees)
open Fixed50.Result (tree)
open Fixed50.Index (interpreter frame applyCode)
open Fixed50.Measured (Record)
open Fixed50.Transcript (OneFile Denotes)
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 12288

def Agreement :=
  ∀ {n : Nat} (q : Fin n) (M : ROM.Machine n) (z : Word),
    let a := atInput q M z
    (∀ i, raw (sample a i) = Numeric.observe a i) ∧
    ∀ b t, Record a b t → read b = Observable.run Observable.initial b

def Presents (p : Word) :=
  (∀ c f, Denotes c f ↔ ∀ x y, y ∈ f x ↔ Sees (tree p (frame c x)) y) ∧
  ∀ f : Word →. Word, Partrec f ↔ ∃ c : Code, ∀ x y, y ∈ f x ↔ Sees (tree p (frame c x)) y

theorem physical (bank : Simulation.Laws) (agree : Compared) : Agreement := by
  intro n q M z
  let a := atInput q M z
  have covers (i : Nat) : ∃ j o, i ≤ j ∧ Walk 0 0 (sample a j) o := by
    have k := Frontier.entry bank q M z
    by_cases e : ∃ w, LogProof.Result (M false) (Contract.input q z) w
    · obtain ⟨w,d⟩ := e
      obtain ⟨y,h⟩ := Frontier.finish bank k ((Cycle.graph q M [] z w).mp d)
      obtain ⟨j,_,_,_,_,_,_,all⟩ := Coverage.release h
      exact ⟨j+i,_,by omega,all i⟩
    · obtain ⟨u,h,_⟩ := Cycle.productive q M [] z e i
      have r := Frontier.live bank k h
      rw [Nat.zero_add] at r
      obtain ⟨j,o,l,⟨walk,_⟩,_⟩ := Coverage.running r
      exact ⟨j,o,l,walk⟩
  have point (i : Nat) : raw (sample a i) = Numeric.observe a i := by
    obtain ⟨j,o,r,d⟩ := covers i
    have g := agree d i
    rw [Witness.cut,Nat.min_eq_right r] at g
    exact g
  refine ⟨point,?_⟩
  intro b t h
  have e := point b.length
  unfold Numeric.observe at e
  rw [(Measured.exactRecord h).2] at e
  unfold Fixed50.PulseRoot.read
  rw [Observable.online,Main.transduce,Capacity.fixed,e]

theorem present (h : Agreement) {n : Nat} (q : Fin n) (M : ROM.Machine n)
    (all : OneFile (file q M)) : Presents (file q M) := by
  let p := file q M
  have graph (c : Code) (x y : Word) :
      y ∈ applyCode c x ↔ Sees (tree p (frame c x)) y := by
    refine ((all.1 c x).2.2.1.direct y).trans ?_
    have e := (h q M (Standard.input (frame c x))).2
    constructor
    · rintro ⟨w,t,r,s⟩
      exact ⟨w,t,r,(e w t r).trans s⟩
    · rintro ⟨w,t,r,s⟩
      exact ⟨w,t,r,(e w t r).symm.trans s⟩
  have specific (c : Code) (f : Word →. Word) :
      Denotes c f ↔ ∀ x y, y ∈ f x ↔ Sees (tree p (frame c x)) y := by
    constructor
    · intro d x y
      rw [← d x]
      exact graph c x y
    · intro d x
      exact Part.ext (fun y => (graph c x y).trans (d x y).symm)
  refine ⟨specific,?_⟩
  intro f
  refine (all.2.2.2.1 f).trans ?_
  apply exists_congr
  intro c
  exact (all.2.1 c f).symm.trans (specific c f)

end
#print axioms Fixed50.WindowProof.physical
#print axioms Fixed50.WindowProof.present
end Fixed50.WindowProof
