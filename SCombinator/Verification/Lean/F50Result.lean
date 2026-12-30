import F50Functional
import F50Checked

/- The hypotheses of the functional argument are discharged here, using
   precisely the physical rows of F50Bank and the checked 47 actions. -/
namespace Fixed50.Result
open Bare Relay Physical
open Relay.JointGraph (Both)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

theorem verified : Simulation.Laws := ⟨Fixed50.Grid.laws.1,Fixed50.Grid.laws.2.1⟩

theorem tape {n} (q : Fin n) (M : ROM.Machine n) (z : Word)
    {R : Word → Prop} (d : ∀ w, LogProof.Result (M false) (Contract.input q z) w ↔ R w) :
    Both (atInput q M z) R :=
  tapeOfLaws verified q M z d

theorem forward {f : Word →. Word} (h : Partrec f) : Universal f :=
  forwardOfLaws verified h

theorem equivalence (f : Word →. Word) : Partrec f ↔ Universal f :=
  equivalenceOfLaws verified f

theorem exactGraph (f : Word →. Word) : Partrec f ↔ ∃ p, Graph p f :=
  graphOfLaws verified f

end
#print axioms Fixed50.Result.verified
#print axioms Fixed50.Result.tape
#print axioms Fixed50.Result.forward
#print axioms Fixed50.Result.equivalence
#print axioms Fixed50.Result.exactGraph
end Fixed50.Result
