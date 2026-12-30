import F50ClockLaw
import F50Synchrony

/- Synchronize the physical 66-step suffix with an arbitrary certified
   decoded run. The two dates are identified by the plateau, not by the
   persistence of the structural response. -/
namespace Fixed50.LastClock
open Bare Relay Physical
open Relay.Product (small read)
open Fixed50.Observable (bits)
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

variable {a z t : Tree} {w y : Word} {k j : Nat} {r : List Tree}

def Tail (a : Tree) (w : Word) (k : Nat) : Prop :=
  ∃ (z : Tree) (r : List Tree) (t : Tree),
    Paid a w k z r t ∧
    let p := Growth.leaves z % 2
    let b := bits a k
    bits a (k+66)=b++word p ∧ entrance (state 1 b) ∧
    timing (state 1 b) p ∧ read small 1 (word p)=List.replicate 66 0

theorem atDate (l : Main.PhysicalLaw a) (e : Observable.Event a y j)
    (h : Paid a w k z r t) : j=k+66 ∧ Tail a w k := by
  have keep := h
  obtain ⟨_,_,u,_,d,_,_,s,i,p,g⟩ := h
  have v := (Observable.trajectory l (k+66)).2.2.2.2.2
  have f : BareEvent.flat (Observable.state a (k+66)) := by
    rw [Observable.atTime u]
    exact d
  refine ⟨((e.2.2.1 (k+66)).mp (v.mp f)).symm,z,r,t,keep,?_⟩
  dsimp only
  rw [← Observable.parities l,← Observable.parities l]
  exact ⟨s,i,p,g⟩

theorem synchronized (laws : Simulation.Laws) {n : Nat} (q : Fin n)
    (M : ROM.Machine n) (x : Word)
    (l : Main.PhysicalLaw (atInput q M x)) (e : Observable.Event (atInput q M x) y j) :
    LogProof.Result (M false) (Contract.input q x) w ↔
      ∃ k, j=k+66 ∧ Tail (atInput q M x) w k := by
  rw [probePaid laws]
  constructor
  · rintro ⟨k,z,r,t,h⟩
    exact ⟨k,atDate l e h⟩
  · rintro ⟨k,_,z,r,t,h,_⟩
    exact ⟨k,z,r,t,h⟩

#print axioms Fixed50.LastClock.atDate
#print axioms Fixed50.LastClock.synchronized
end Fixed50.LastClock
