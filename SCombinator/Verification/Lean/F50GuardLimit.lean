import F50Exclusion
import F50GuardedRun
import F50Incomplete

/- Compare a true service guarantee on the full program region with the
   physical counterexample. Both use the same two bank laws. -/
namespace Fixed50.GuardLimit
open Bare Bare.Tree Relay Physical Free
open Fixed50.IllegalTrace (input written)
open Fixed50.Price (wrapped)
open Fixed50.Safety (cursor)
open Fixed50.Recall (readRaw)
open Fixed50.Retrospect (Visits)
open Fixed50.Exclusion (Outside)
open Fixed50.GuardedRun (Recorded)
open Fixed50.FrontRow (front)
open Fixed50.Truncated (bad memory)
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192

def ValidService := ∀ {n : Nat} {p : Fin n} {M : ROM.Machine n} {z : Word}
    {t : Config} {w : List Tree}, Recorded p M z t w →
    t ≠ bad ∧ (step t=none ↔ t.phase=Phase.run .stop) ∧ Future.Ready t w ∧
    ∀ i, front t=some i → i.edges≠[] ∧
      ∀ e ∈ i.edges, allowed e t=true ∧
        Recorded p M z (update i e t) (addition i.phase e ++ w)

def Spurious :=
  bad.safe ∧ Future.Ready bad memory ∧ step bad=none ∧ bad.phase ≠ Phase.run .stop ∧
    Outside (seed input) ∧
    ∃ n z l, 32 ≤ n ∧ Visits (seed input) n (wrapped input (cursor rows z l)) ∧
      written z l ∧ readRaw (wrapped input (cursor rows z l))=none ∧
      ∀ x, Path x (wrapped input (cursor rows z l)) → Outside x

theorem service (law : Simulation.Laws) : ValidService := by
  intro n p M z t w h
  obtain ⟨_,f,g⟩ := GuardedRun.service law h
  refine ⟨?_,(GuardedRun.provenance h).2.2.2.2.1,f,?_⟩
  · intro e
    subst t
    exact GuardedRun.impossible p M z w h
  · intro i d
    obtain ⟨_,_,_,_,_,_,b,k⟩ := g i d
    exact ⟨b,fun e m => ⟨(k e m).1,(k e m).2.2⟩⟩

theorem limit (law : Simulation.Laws) : ValidService ∧ Spurious := by
  obtain ⟨a,_,_,_,r,_,_,_,s,_⟩ := Truncated.counterexample
  exact ⟨service law,a,r,s,Truncated.blocked.2.2.1,Exclusion.separatedOfLaws law⟩

#print axioms Fixed50.GuardLimit.service
#print axioms Fixed50.GuardLimit.limit
end Fixed50.GuardLimit
