import F50IllegalTrace
import F50Field
import F50Lawful

/- A persistent field already excludes the anomalous trace from the
   entire free cone of every well-formed file, not just from H or LO. -/
namespace Fixed50.Exclusion
open Bare Bare.Tree Relay Physical Free
open Fixed50.IllegalTrace (input written)
open Fixed50.Price (wrapped)
open Fixed50.Safety (body cursor)
open Fixed50.Recall (readRaw)
open Fixed50.Retrospect (Visits)
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {x t : Tree}

def Outside (t : Tree) :=
  ∀ (n : Nat) (q : Fin n) (M : ROM.Machine n) (z : Word), ¬ Path (atInput q M z) t

theorem rejectOfLaws (law : Simulation.Laws) (h : Extract.memory t = some (body input)) :
    readRaw t = none ∧ Outside t := by
  have v := Extract.capNe (Free.Path.nil (Orientation.bottom controller))
  have g : readRaw t = none := by
    rw [readRaw,h,Option.bind_some,body,Extract.cellsLoad _ v,Recall.readCells,Option.bind_some]
    rfl
  refine ⟨g,?_⟩
  intro n q M z k
  have f := Recall.recoverVia law k
  rw [g] at f
  contradiction

theorem reject (h : Extract.memory t = some (body input)) :
    readRaw t = none ∧ Outside t :=
  rejectOfLaws Result.verified h

theorem rawOfLaws (law : Simulation.Laws) : readRaw (seed input) = none ∧ Outside (seed input) :=
  rejectOfLaws law (Extract.direct (ys:=[BinaryShell.program controller,Boot.marker 0]) (by decide) rfl)

theorem raw : readRaw (seed input) = none ∧ Outside (seed input) := rawOfLaws Result.verified

theorem paddedOfLaws (law : Simulation.Laws) (z : Tree) (l : List Tree) :
    let a := wrapped input (cursor rows z l)
    readRaw a = none ∧ Outside a := by
  let r := cursor rows z l
  let u := app r (BinaryShell.residue controller (body input))
  have ar : 3 ≤ LeftmostH.ar r := by
    unfold r cursor
    rw [LeftmostH.width]
    exact Nat.le_trans (Physical.active rows _) (Nat.le_add_right _ _)
  have f : 3 ≤ (args u []).length := by
    rw [Preserve.widthArgs]
    exact Nat.le_trans ar (Nat.le_succ _)
  exact rejectOfLaws law (Extract.padded f (BinaryShell.argCat u [] [Boot.pad (body input)]))

theorem padded (z : Tree) (l : List Tree) :
    let a := wrapped input (cursor rows z l)
    readRaw a = none ∧ Outside a :=
  paddedOfLaws Result.verified z l

theorem ancestor (h : Path x t) (u : Outside t) : Outside x :=
  fun _ _ _ _ g => u _ _ _ _ (g.trans h)

theorem separatedOfLaws (law : Simulation.Laws) :
    Outside (seed input) ∧
    ∃ n z l, 32 ≤ n ∧ Visits (seed input) n (wrapped input (cursor rows z l)) ∧
      written z l ∧ readRaw (wrapped input (cursor rows z l)) = none ∧
      ∀ x, Path x (wrapped input (cursor rows z l)) → Outside x := by
  obtain ⟨_,_,n,z,l,h,g,v⟩ := IllegalTrace.physicalOfLaws law
  exact ⟨(rawOfLaws law).2,n,z,l,h,g,v,(paddedOfLaws law z l).1,fun _ e => ancestor e (paddedOfLaws law z l).2⟩

theorem separated :
    Outside (seed input) ∧
    ∃ n z l, 32 ≤ n ∧ Visits (seed input) n (wrapped input (cursor rows z l)) ∧
      written z l ∧ readRaw (wrapped input (cursor rows z l)) = none ∧
      ∀ x, Path x (wrapped input (cursor rows z l)) → Outside x :=
  separatedOfLaws Result.verified

#print axioms Fixed50.Exclusion.reject
#print axioms Fixed50.Exclusion.raw
#print axioms Fixed50.Exclusion.padded
#print axioms Fixed50.Exclusion.ancestor
#print axioms Fixed50.Exclusion.separated
end Fixed50.Exclusion
