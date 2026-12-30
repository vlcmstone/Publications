import F50LastSignature

/- Match the last open probe to the configuration which calls it.
   The earlier prefix and the residual stack are not chosen afterwards. -/
namespace Fixed50.LastClock
open Bare Bare.Tree Relay Physical
open Relay.Engine (K Y slots)
open Relay.Taps.Model (short)
open Contract (chain)
open Growth (leaves)
open OutputGuard (J)
set_option maxHeartbeats 2600000
set_option maxRecDepth 12288


variable {x y u : Tree} {w : Word} {m n : Nat}

theorem align (a : Beacon.Trace m x y) (b : Beacon.Trace n x u)
    (hy : Beacon.On y) (hu : Beacon.On u) : m=n ∧ y=u := by
  have l : m ≤ n := Nat.le_of_not_gt (fun e => a.before e b.base.endAt hu)
  have g : n ≤ m := Nat.le_of_not_gt (fun e => b.before e a.base.endAt hy)
  have e := Nat.le_antisymm l g
  subst n
  exact ⟨rfl,Option.some.inj (a.base.endAt.symm.trans b.base.endAt)⟩

def Probe (z : Tree) (r : List Tree) (y : Tree) (w : Word) :=
  ∃ (l d : List Tree), y=chain J (Beacon.flag::l) ∧ Beacon.Notes l w ∧
    d.length=66 ∧ spectrum z d ∧ Relay.Trace (chain (term z) r) d y ∧
    Beacon.Trace 66 (chain (term z) r) y

def Clocked (x : Tree) (w : Word) :=
  ∃ (k : Nat) (z : Tree) (r : List Tree) (y : Tree),
    Beacon.Trace k x (chain (term z) r) ∧ Probe z r y w

theorem stop {v : Rows.State} (h : Simulation.At rows (.run v) x)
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
  obtain ⟨k,_,e,z,l,mem,notes,g,rfl⟩ := Simulation.bypass Result.verified cut off a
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
  obtain ⟨j,l',notes',endAt⟩ := Simulation.stop Result.verified h s
  have eq := align ((e.comp ten).comp tr) endAt (signal z (t++r)) (Beacon.remain (.nil _))
  exact ⟨k,z,r,_,mem,note,e.comp ten,l',d,eq.2,notes',len,sp,dup,tr⟩

theorem prepend (a : Beacon.Trace n x u) (b : Clocked u w) : Clocked x w := by
  obtain ⟨_,z,r,y,e,f⟩ := b
  exact ⟨_,z,r,y,a.comp e,f⟩

theorem pending (h : Clocked x w) :
    ∃ k l, 0<k ∧ Beacon.Notes l w ∧ Beacon.Trace k x (chain J (Beacon.flag::l)) := by
  obtain ⟨k,z,r,y,e,l,_,rfl,notes,_,_,_,tr⟩ := h
  exact ⟨k+66,l,by omega,notes,e.comp tr⟩

#print axioms Fixed50.LastClock.align
#print axioms Fixed50.LastClock.stop
#print axioms Fixed50.LastClock.prepend
#print axioms Fixed50.LastClock.pending
end Fixed50.LastClock
