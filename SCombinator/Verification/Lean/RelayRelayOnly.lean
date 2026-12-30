import RelayConnection
import RelayPens
import RelayGridInit
import RelayGridWide

namespace Relay.RelayOnly
open Compile Blocks
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem reads : Bank.Reads .relay :=
  Layers.reads (Grid.Init.init .relay) Grid.Wide.allLayers
theorem writes : Bank.Writes .relay := Invoice.Wide.writes
def realization {n : Nat} (T : Tape.TM n) (q : Fin n) (x : List Bool) :
    Refine.Realization (Blocks.core .relay (layout .relay n T q) x) (Blocks.init T q x) :=
  Connection.witness reads writes T q x
theorem simulates : Standard.Simulates (layout .relay) :=
  Connection.relay reads writes
theorem partrec (f : Standard.Words →. Standard.Words) :
    Partrec f ↔ Transfer.implements .relay (layout .relay) f :=
  Connection.equivalence reads writes f

#print axioms Relay.RelayOnly.reads
#print axioms Relay.RelayOnly.writes
#print axioms Relay.RelayOnly.realization
#print axioms Relay.RelayOnly.simulates
#print axioms Relay.RelayOnly.partrec
end Relay.RelayOnly
