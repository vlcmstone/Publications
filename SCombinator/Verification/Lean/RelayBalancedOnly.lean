import RelayConnection
import RelayShortPens
import RelayGridInit
import RelayGridShort

namespace Relay.BalancedOnly
open Compile Blocks
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem reads : Bank.Reads .balanced :=
  Layers.reads (Grid.Init.init .balanced) Grid.Short.allLayers
theorem writes : Bank.Writes .balanced := Invoice.Short.writes
def realization {n : Nat} (T : Tape.TM n) (q : Fin n) (x : List Bool) :
    Refine.Realization (Blocks.core .balanced (layout .balanced n T q) x) (Blocks.init T q x) :=
  Connection.witness reads writes T q x
theorem simulates : Transfer.SimulatesWith .balanced (layout .balanced) :=
  Connection.balanced reads writes
theorem partrec (f : Standard.Words →. Standard.Words) :
    Partrec f ↔ Transfer.implements .balanced (layout .balanced) f :=
  Connection.equivalence reads writes f

#print axioms Relay.BalancedOnly.reads
#print axioms Relay.BalancedOnly.writes
#print axioms Relay.BalancedOnly.realization
#print axioms Relay.BalancedOnly.simulates
#print axioms Relay.BalancedOnly.partrec
end Relay.BalancedOnly
