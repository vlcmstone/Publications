import F50LastClock

/- Transport the actual duplication list through both physical wrappers.
   This rules out a proof about a stripped interpreter only. -/
namespace Fixed50.LastClock
open Bare Bare.Tree Relay Physical
open Relay.Engine (K Y slots)
open Relay.Taps.Model (short)
open Contract (chain)
open Growth (leaves)
open OutputGuard (J)
set_option maxHeartbeats 2600000
set_option maxRecDepth 12288

def wrapper (v : Word) :=
  [BinaryShell.residue controller (Safety.body v),Boot.pad (Safety.body v)]
open LeftmostH (ar)
variable {n : Nat} {p : Fin n} {M : ROM.Machine n}
  {x y : Tree} {w z : Word} {b : Decision.St}

theorem fromReport (e : Simulation.At rows (.run (Rows.embed b)) x)
    (h : Cycle.Report b w) : Clocked x w := by
  induction h generalizing x with
  | @halt a b t d =>
    obtain ⟨_,_,_,u,j⟩ := Simulation.round Result.verified e t
    have r : (Rows.embed b).pc = .stop := by change Rows.label b.p = _;rw [d];rfl
    obtain ⟨k,z,l,v,_,_,f,g⟩ := stop j r
    exact prepend u ⟨_,z,l,v,f,g⟩
  | cont t _ _ ih =>
    obtain ⟨_,_,_,u,j⟩ := Simulation.round Result.verified e t
    exact prepend u (ih j)

theorem padded {m : Nat} (a : Beacon.Trace m x y) (d : 3 ≤ ar y) (v : Word) :
    Beacon.Trace m (chain x (wrapper v)) (chain y (wrapper v)) := by
  let r := Safety.body v
  let f := BinaryShell.residue controller r
  have b := BinaryShell.extend a d (by simp [BinaryShell.residue]) (BinaryShell.noMark controller r)
  have k : 3 ≤ ar (app y f) := Nat.le_trans d (Nat.le_succ _)
  exact (BinaryShell.extend b.2 k (by simp [Boot.tail]) (Boot.noMark 0 (BinaryShell.data r))).2

theorem wrap {v : Word} (h : Clocked (Safety.core v) w) : Clocked (seed v) w := by
  obtain ⟨k,z,r,y,a,l,d,rfl,n,m,g,f,t⟩ := h
  have ar' := Beacon.high (Beacon.suffixOn (a:=J) (by decide) l)
  have b := padded t ar' v
  let u := Safety.body v
  have ar0 := (BinaryShell.extend (x:=BinaryShell.residue controller u) t ar'
    (by simp [BinaryShell.residue]) (BinaryShell.noMark controller u)).1
  have tr := BinaryShell.liftTrace controller u a ar0
  have lifted := Boot.liftTrace tr (Nat.le_trans ar0 (Nat.le_succ _))
  have p := f.suffix (wrapper v)
  have note : Beacon.Notes (l++wrapper v) w := by
    have j := Boot.appendNotes (BinaryShell.appendNotes n controller u) 0 (BinaryShell.data u)
    rw [List.append_assoc] at j
    exact j
  have pre : Beacon.Trace (1+(2+k)) (seed v) (chain (chain (term z) r) (wrapper v)) := lifted
  rw [Growth.cat (term z) r (wrapper v)] at pre b p
  rw [Growth.cat J (Beacon.flag::l) (wrapper v),List.cons_append] at b p
  exact ⟨_,z,_,_,pre,_,d,rfl,note,m,g,p,b⟩

theorem source (p : Fin n) (M : ROM.Machine n) (z w : Word) :
    LogProof.Result (M false) (Contract.input p z) w ↔ Clocked (atInput p M z) w := by
  constructor
  · intro j
    have a := (Cycle.graph p M [] z w).mp j
    obtain ⟨_,_,_,e,b⟩ := Simulation.charged Result.verified (file p M) z
    apply wrap
    exact prepend e (fromReport (b:=Cycle.launch p M [] z) b a)
  · intro h
    obtain ⟨k,l,_,note,tr⟩ := pending h
    have a : Beacon.Answer LeftmostH.iter (atInput p M z) w :=
      ⟨k,_,tr.base.endAt,Beacon.remain (.nil _),Durable.forever (Beacon.marked note) (.nil _)⟩
    exact (BinaryLift.functional (Simulation.source Result.verified p M z) w).2.1.mpr a

theorem only {k : Nat} {z : Tree} {r : List Tree}
    (a : Beacon.Trace k x (chain (term z) r)) (b : Probe z r y w) :
    orbit x (k+66)=some y ∧ LeftmostH.iter x (k+66)=some y ∧
      BareEvent.flat y ∧ Beacon.On y ∧ Durable.read y=w ∧
      (∀ j v, (orbit x j=some v ∨ LeftmostH.iter x j=some v) → BareEvent.flat v →
        j=k+66 ∧ v=y) := by
  obtain ⟨l,_,rfl,note,_,_,_,t⟩ := b
  have d := (a.comp t).base
  have on : Beacon.On (chain J (Beacon.flag::l)) := Beacon.remain (.nil _)
  refine ⟨(Beacon.pull _ _ on).mpr d.endAt,d.endAt,?_,on,
    Durable.forever (Beacon.marked note) (.nil _),?_⟩
  · apply (BareEvent.sizeSignal _).mpr
    simp [LogProof.Dup,Contract.argsChain,args,J,OutputGuard.M,OutputGuard.F,OutputGuard.T]
  · intro j v e flat
    have g := (BareEvent.sizeSignal _).mp flat
    have k' := e.elim (LogProof.dupTime _ _ _ g).mp id
    have eq := UniqueSignal.only d k' g
    subst j
    exact ⟨rfl,Option.some.inj (k'.symm.trans d.endAt)⟩

#print axioms Fixed50.LastClock.fromReport
#print axioms Fixed50.LastClock.padded
#print axioms Fixed50.LastClock.wrap
#print axioms Fixed50.LastClock.source
#print axioms Fixed50.LastClock.only
end Fixed50.LastClock
