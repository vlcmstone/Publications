import F50ClockStream

/- Separate the cost of the 47 closed bank checks from the last probe.
   Specializations of LastClock.stop, fromReport, source and finalProbe.
   All other physical and language lemmas retain their original proofs. -/
namespace Fixed50.LastClock
open Bare Bare.Tree Relay Physical
open Relay.Engine (K Y slots)
open Relay.Taps.Model (short)
open Contract (chain)
open Growth (leaves)
open OutputGuard (J)
set_option maxHeartbeats 2600000
set_option maxRecDepth 12288

variable {n : Nat} {x : Tree} {w : Word} {b : Decision.St}
variable (laws : Simulation.Laws)
include laws

theorem stopPaid {v : Rows.State} (h : Simulation.At rows (.run v) x)
    (s : v.pc = .stop) :
    ∃ (k : Nat) (z : Tree) (r : List Tree) (y : Tree),
      Trial.Memory (.run v) z ∧ Beacon.Notes r v.out ∧
      Beacon.Trace (k+10) x (chain (term z) r) ∧ Probe z r y v.out := by
  have cut : rows = ([] ++ rows.take 49) ++ [Billing.last] := Billing.boundary.1
  have off : ∀ i ∈ rows.take 49, enabled i (.run v)=false :=
    fun i m => Simulation.disabled s i (List.mem_of_mem_take m)
  have a : Simulation.At (rows.take 49 ++ [Billing.last]) (.run v) x := by
    rw [← Billing.boundary.1]
    exact h
  obtain ⟨k,_,e,z,l,mem,notes,g,rfl⟩ := Simulation.bypass laws cut off a
  have hold := mem
  obtain ⟨_,_,old⟩ := hold
  have m := Engine.move31 old.size (Safety.prog []) (Safety.broad Billing.last)
    (Safety.query Billing.last (address []))
  obtain ⟨r,note,p⟩ := m.applyTo notes
  have b : Growth.LargePath 2 10 (Safety.cursor [Billing.last] z l) (chain (term z) r) := p
  obtain ⟨ten,good⟩ := Clean.trace g b
  obtain ⟨d,t,len,_,sp,dup⟩ := measured z r
  have tr := (Clean.reduce good dup (enough sp)).1
  rw [len] at tr
  obtain ⟨j,l',notes',endAt⟩ := Simulation.stop laws h s
  have eq := align ((e.comp ten).comp tr) endAt (signal z (t++r)) (Beacon.remain (.nil _))
  exact ⟨k,z,r,_,mem,note,e.comp ten,l',d,eq.2,notes',len,sp,dup,tr⟩

theorem fromPaid (e : Simulation.At rows (.run (Rows.embed b)) x)
    (h : Cycle.Report b w) : Clocked x w := by
  induction h generalizing x with
  | @halt a b t d =>
    obtain ⟨_,_,_,u,j⟩ := Simulation.round laws e t
    have r : (Rows.embed b).pc = .stop := by change Rows.label b.p = _;rw [d];rfl
    obtain ⟨k,z,l,v,_,_,f,g⟩ := stopPaid laws j r
    exact prepend u ⟨_,z,l,v,f,g⟩
  | cont t _ _ ih =>
    obtain ⟨_,_,_,u,j⟩ := Simulation.round laws e t
    exact prepend u (ih j)

theorem outcomePaid (p : Fin n) (M : ROM.Machine n) (z w : Word) :
    LogProof.Result (M false) (Contract.input p z) w ↔ Clocked (atInput p M z) w := by
  constructor
  · intro j
    have a := (Cycle.graph p M [] z w).mp j
    obtain ⟨_,_,_,e,b⟩ := Simulation.charged laws (file p M) z
    apply wrap
    exact prepend e (fromPaid laws (b:=Cycle.launch p M [] z) b a)
  · intro h
    obtain ⟨k,l,_,note,tr⟩ := pending h
    have a : Beacon.Answer LeftmostH.iter (atInput p M z) w :=
      ⟨k,_,tr.base.endAt,Beacon.remain (.nil _),Durable.forever (Beacon.marked note) (.nil _)⟩
    exact (BinaryLift.functional (Simulation.source laws p M z) w).2.1.mpr a

theorem probePaid (p : Fin n) (M : ROM.Machine n) (z w : Word) :
    LogProof.Result (M false) (Contract.input p z) w ↔
      ∃ k t r y, Paid (atInput p M z) w k t r y := by
  constructor
  · intro j
    have e := (Cycle.graph p M [] z w).mp j
    obtain ⟨_,u⟩ := Frontier.finish laws (Frontier.entry laws p M z) e
    obtain ⟨k,t,r,y,a,b⟩ := (outcomePaid laws p M z w).mp j
    exact ⟨k,t,r,y,close a b (Coverage.release u)⟩
  · rintro ⟨k,t,r,y,h⟩
    exact (outcomePaid laws p M z w).mpr ⟨k,t,r,y,h.1,h.2.1⟩

#print axioms Fixed50.LastClock.stopPaid
#print axioms Fixed50.LastClock.fromPaid
#print axioms Fixed50.LastClock.outcomePaid
#print axioms Fixed50.LastClock.probePaid
end Fixed50.LastClock
