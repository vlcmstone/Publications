import F50Chain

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

theorem bank (initial : Link.Ready) (paid : Link.PaidAll) :
    Simulation.Laws := Link.laws initial paid

end
#print axioms Fixed50.Chain.bank
end Fixed50.Chain
