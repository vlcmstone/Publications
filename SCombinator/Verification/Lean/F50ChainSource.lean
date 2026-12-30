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

theorem source : Source := by
  obtain ⟨n,q,M,g⟩ := LinearBridge.linearPost Index.interpreterRec
  refine ⟨n+n,PostBridge.compile M,PostBridge.base q,?_⟩
  intro x w
  exact (Input.bridge M q (LinearBridge.literal x) w).symm.trans (g x w)

end
#print axioms Fixed50.Chain.source
end Fixed50.Chain
