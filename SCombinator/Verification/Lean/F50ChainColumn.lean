import F50Chain
import F50CutRoot

namespace Fixed50.Chain
open Bare Relay Physical
open Nat.Partrec (Code)
open Fixed50.Index (interpreter applyCode frame)
open Fixed50.Result (tree)
open Fixed50.WordRoot (SourceLaw Program)
open Fixed50.Single (Facts)
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

theorem transfer (law : Simulation.Laws) : Transfer :=
  fun _ _ _ h => Guarded.column law h

end
#print axioms Fixed50.Chain.transfer
end Fixed50.Chain
