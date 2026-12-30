import F50Truncated
import F50Retrospect

/- The physical program can run a successful trial on a one-bit
   truncated channel. The trial is visible in the carrier even though
   the logical edit would be illegal. This is outside the file image. -/
namespace Fixed50.IllegalTrace
open Bare Bare.Tree Relay Physical Engine Drive Stacks
open Fixed50.Truncated (memory bad)
open Fixed50.Logbook (At)
open Fixed50.Safety (cursor)
open Fixed50.Price (wrapped)
open Fixed50.Retrospect (Visits)
set_option maxHeartbeats 2300000
set_option maxRecDepth 12288

def input : Word := [true]
def rest := rows.drop 3
def headRows := rows.take 2

theorem position : rows = headRows ++ Truncated.line::rest ∧ Future.Silent bad headRows ∧
    enabled Truncated.line bad = true := by
  refine ⟨by rfl',?_,rfl⟩
  intro i h
  change i ∈ [Line.old ⟨0,.probe,0,[],0,none,3⟩,Line.separate] at h
  rcases List.mem_cons.mp h with rfl|u
  · rfl
  · have g := List.mem_singleton.mp u
    subst i
    rfl

theorem atLineOfLaws (law : Simulation.Laws) :
    ∃ k x, 12 ≤ k ∧ Beacon.Trace k (Safety.core input) x ∧ At input [] (Truncated.line::rest) bad x := by
  obtain ⟨l,g,e,j⟩ := Safety.beginAt input
  have ctrl := Safety.prog rows
  have loaded := Safety.loaded input
  have old : Stack .right (Orientation.bottom controller) (data input) (Safety.body input) :=
    Machine.load (Stacks.bottom ctrl) (Safety.large input)
  have h : At input [] rows bad (cursor rows (Safety.firstArg input) l) :=
    ⟨_,l,.init input (by decide),old.shift (Safety.head input)
      ⟨fun _ a => ⟨_,move7 ctrl loaded a⟩,fun _ a => ⟨_,move8 ctrl loaded a⟩⟩,
      g,j,Votes.root input,rfl⟩
  have d : rows = ([] ++ headRows) ++ (Truncated.line::rest) := position.1
  have u : At input [] (headRows++Truncated.line::rest) bad (cursor rows (Safety.firstArg input) l) :=
    position.1 ▸ h
  obtain ⟨n,y,b,t,v⟩ := Retrospect.bypassOfLaws law d position.2.1 u
  change 2 ≤ n at b
  exact ⟨10+n,y,by omega,e.comp t,v⟩

theorem atLine :
    ∃ k x, 12 ≤ k ∧ Beacon.Trace k (Safety.core input) x ∧ At input [] (Truncated.line::rest) bad x :=
  atLineOfLaws Result.verified

def written (z : Tree) (l : List Tree) :=
  Stack .right (Orientation.bottom controller) (Trial.issued Truncated.line ++ memory) z ∧
  Beacon.Notes l [] ∧ Votes.Seen z (Safety.body input) [66] rows [] ∧
  Votes.bits z = [false,false,true]

theorem resetOfLaws (law : Simulation.Laws) :
    ∃ n z l, 29 ≤ n ∧ Beacon.Trace n (Safety.core input) (cursor rows z l) ∧ written z l := by
  obtain ⟨k,_,b,t,z,l,h,g,o,c,v,rfl⟩ := atLineOfLaws law
  obtain ⟨n,_,x,y,pos,bx,stack,paid,note,path⟩ :=
    Logbook.shot law.reads law.writes position.1 h g o
  unfold Trial.carrier at path paid
  rw [position.2.2] at path paid note
  have go := move28 bx (bySnap (Safety.prog rest) g.size) stack.size (Safety.prog rows)
  obtain ⟨out,note',j⟩ := go.applyTo note
  have seen : Votes.Seen y (Safety.body input) [66] rows [] :=
    Votes.transport paid (Votes.win position.1 v x)
  obtain ⟨u,_⟩ := Clean.trace c (Drive.comp path j)
  exact ⟨k+(n+16),y,out,by omega,t.comp u,stack,note',seen,seen.2.1.trans (by rfl')⟩

theorem reset :
    ∃ n z l, 29 ≤ n ∧ Beacon.Trace n (Safety.core input) (cursor rows z l) ∧ written z l :=
  resetOfLaws Result.verified

theorem physicalOfLaws (law : Simulation.Laws) :
    step bad = none ∧ (∀ i e, ¬ Future.Choice bad i e) ∧
    ∃ n z l, 32 ≤ n ∧ Visits (seed input) n (wrapped input (cursor rows z l)) ∧ written z l := by
  obtain ⟨k,z,l,b,t,w⟩ := resetOfLaws law
  let r := cursor rows z l
  have ar : 3 ≤ LeftmostH.ar r := by
    unfold r cursor
    rw [LeftmostH.width]
    exact Nat.le_trans (Physical.active rows _) (Nat.le_add_right _ _)
  have path := BinaryShell.liftTrace controller (Safety.body input) t ar
  have ar' : 3 ≤ LeftmostH.ar (app r (BinaryShell.residue controller (Safety.body input))) :=
    Nat.le_trans ar (Nat.le_succ _)
  have endAr : 3 ≤ LeftmostH.ar (wrapped input r) := Nat.le_trans ar' (Nat.le_succ _)
  have lifted := Boot.liftTrace path ar'
  have lo := lifted.base.endAt
  have head := (LeftmostH.atTime _ _ _ endAr).mpr lo
  exact ⟨Truncated.blocked.2.1,Truncated.blocked.2.2.2,1+(2+k),z,l,by omega,⟨lifted,head,lo⟩,w⟩

theorem physical :
    step bad = none ∧ (∀ i e, ¬ Future.Choice bad i e) ∧
    ∃ n z l, 32 ≤ n ∧ Visits (seed input) n (wrapped input (cursor rows z l)) ∧ written z l :=
  physicalOfLaws Result.verified

#print axioms Fixed50.IllegalTrace.position
#print axioms Fixed50.IllegalTrace.atLine
#print axioms Fixed50.IllegalTrace.reset
#print axioms Fixed50.IllegalTrace.physical
end Fixed50.IllegalTrace
