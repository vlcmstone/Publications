import F50ClockSeed
import F50ClockCut
import F50Coverage

/- The physical and grammatical factorizations use the same cut.
   Match the two final dates by uniqueness of the flat redex, then
   match the two prefixes by the length of the common final arc. -/
namespace Fixed50.LastClock
open Bare Bare.Tree Relay Physical
open Relay.Engine (K Y slots)
open Relay.Taps.Model (short)
open Contract (chain)
open Growth (leaves)
open OutputGuard (J)
set_option maxHeartbeats 2600000
set_option maxRecDepth 12288

open Relay.Witness (sample)
open Relay.Product (small read)
variable {n : Nat} {p : Fin n} {M : ROM.Machine n}
  {x y : Tree} {w z : Word} {k : Nat}

theorem splitSample (e : orbit x k=some y) (i : Nat) :
    sample x (k+i) = sample x k ++ sample y i := by
  induction k generalizing x with
  | zero =>
    change some x=some y at e
    cases e
    rw [Nat.zero_add]
    rfl
  | succ k ih =>
    cases h : H x with
    | none =>
      have stuck (j : Nat) : orbit x (j+1)=none := by
        induction j with
        | zero => exact h
        | succ j hj => rw [orbit,hj];rfl
      rw [stuck] at e
      contradiction
    | some u =>
      rw [Free.shift h] at e
      simp only [Nat.succ_add,sample,h,ih e,List.cons_append]

theorem width66 (p : Nat) : (word p).length=66 := by
  rw [word,List.length_map,bounds.1]

theorem matching {a b c d : Word} (e : a++b=c++d) (h : b.length=d.length) : a=c := by
  have t := congrArg List.length e
  rw [List.length_append,List.length_append] at t
  have g : a.length=c.length := by omega
  have k := congrArg (List.take a.length) e
  rw [List.take_left,g,List.take_left] at k
  exact k

def Paid (x : Tree) (w : Word) (k : Nat) (z : Tree) (r : List Tree) (y : Tree) :=
  let b := sample x k
  let p := leaves z%2
  Beacon.Trace k x (chain (term z) r) ∧ Probe z r y w ∧
  orbit x (k+66)=some y ∧ LeftmostH.iter x (k+66)=some y ∧
  BareEvent.flat y ∧ Beacon.On y ∧ Durable.read y=w ∧
  sample x (k+66)=b++word p ∧ entrance (state 1 b) ∧
  timing (state 1 b) p ∧ read small 1 (word p)=List.replicate 66 0

theorem close {z : Tree} {r : List Tree}
    (a : Beacon.Trace k x (chain (term z) r)) (f : Probe z r y w)
    (b : Emission.Halt x w) : Paid x w k z r y := by
  obtain ⟨o,l,flat,on,out,unique⟩ := LastClock.only a f
  obtain ⟨j,u,os,atJ,h,_,_,walk⟩ := b
  have e := (unique j u (.inl atJ) h).1
  rw [e] at walk
  have g : Envelope.Walk 0 0 (sample x (k+66)) (os++[3]) := by
    simpa only [Nat.add_zero,show sample u 0=[] from rfl,List.map_nil,List.append_nil] using walk 0
  obtain ⟨d,v,s,t,c⟩ := warm g
  have high : 3 ≤ LeftmostH.ar (chain (term z) r) := by
    rw [LeftmostH.width]
    exact Nat.le_trans (show 3 ≤ LeftmostH.ar (term z) from Nat.le_refl 3) (Nat.le_add_right _ _)
  have atK : orbit x k = some (chain (term z) r) := by
    exact (LeftmostH.atTime _ _ _ high).mpr a.base.endAt
  have q := splitSample atK 66
  rw [sample66 f] at q
  have v' := matching (s.symm.trans q) (t.trans (width66 _).symm)
  rw [v'] at c
  have m : leaves z%2 < 2 := Nat.mod_lt _ (by decide)
  exact ⟨a,f,o,l,flat,on,out,q,c,readAt c m,(cold m).1⟩

theorem finalProbe (p : Fin n) (M : ROM.Machine n) (z w : Word) :
    LogProof.Result (M false) (Contract.input p z) w ↔
      ∃ k t r y, Paid (atInput p M z) w k t r y := by
  constructor
  · intro j
    have e := (Cycle.graph p M [] z w).mp j
    obtain ⟨_,u⟩ := Frontier.finish Result.verified (Frontier.entry Result.verified p M z) e
    obtain ⟨k,t,r,y,a,b⟩ := (source p M z w).mp j
    exact ⟨k,t,r,y,close a b (Coverage.release u)⟩
  · rintro ⟨k,t,r,y,h⟩
    exact (source p M z w).mpr ⟨k,t,r,y,h.1,h.2.1⟩

#print axioms Fixed50.LastClock.splitSample
#print axioms Fixed50.LastClock.width66
#print axioms Fixed50.LastClock.matching
#print axioms Fixed50.LastClock.close
#print axioms Fixed50.LastClock.finalProbe
end Fixed50.LastClock
