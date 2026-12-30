import F50Recall
import F50Result

/- The sufficient projection here is productivity of the core without
   the final field. There is no hypothesis on equality of developments. -/
namespace Fixed50.Recall
open Bare Bare.Tree Relay Physical Free
open Input (load)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288
variable {n : Nat} {q : Fin n} {M : ROM.Machine n} {z : Word} {t : Tree}

theorem unpadded (q : Fin n) (M : ROM.Machine n) (z : Word) :
    JointGraph.Both (BinaryShell.seed controller (Safety.body (channel (file q M) z)))
      (LogProof.Result (M false) (Contract.input q z)) := by
  have s := BinaryLift.lift (Refine.source q M [] z
    (Simulation.realization Result.verified (file q M) z))
  refine ⟨s,fun y => ?_⟩
  obtain ⟨h,l,t,g⟩ := BinaryLift.functional s y
  obtain ⟨a,b,c⟩ := BinaryLift.first s y
  exact ⟨h,l,t,g,a,b,c,BinaryLift.eventual s y,BinaryLift.parallel s y⟩

theorem last (h : Path (atInput q M z) t) :
    ∃ (ys : List Tree) (cap : Tree), Path (Orientation.bottom controller) cap ∧
      let u := load (data (channel (file q M) z)) cap
      ((List.length ys=2 ∧ args t []=ys++[BinaryShell.data u]) ∨
       (3≤List.length ys ∧ args t []=ys++[Boot.pad u])) := by
  obtain ⟨ys,b,e,k⟩ := Preserve.shape (unpadded q M z) h
  obtain ⟨a,rfl,g⟩ := Preserve.loadPath (protectedData (channel (file q M) z)) e
  exact ⟨ys,a,g,k⟩

theorem recover (h : Path (atInput q M z) t) : readRaw t = some (file q M,z) := by
  obtain ⟨ys,cap,d,e⟩ := last h
  apply decoded d
  rcases e with ⟨l,a⟩|⟨l,a⟩
  · exact Extract.direct l a
  · exact Extract.padded l a

theorem common {m} {a : Fin m} {N : ROM.Machine m} {x : Word}
    (h : Path (atInput q M z) t) (k : Path (atInput a N x) t) :
    file q M = file a N ∧ z=x := by
  exact Prod.mk.inj (Option.some.inj ((recover h).symm.trans (recover k)))

theorem digitsUnique {p a w x : Word} (h : channel p w = channel a x) :
    p=a ∧ w=x := by
  have d := congrArg unframe h
  rw [split,split] at d
  exact Prod.mk.inj (Option.some.inj d)

#print axioms Fixed50.Recall.unpadded
#print axioms Fixed50.Recall.last
#print axioms Fixed50.Recall.recover
#print axioms Fixed50.Recall.common
#print axioms Fixed50.Recall.digitsUnique
end Fixed50.Recall
