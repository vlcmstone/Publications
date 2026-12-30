import RelayRoot
import RelayRelayOnly
import RelayBalancedOnly

/- Deterministic H, first writer of row 8. The second version replaces
   both the input blocks and all the writers that produce these blocks. -/
namespace Relay.Certificate
open Bare Compile Blocks
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable (v : Version)

theorem finite : Layers.Finite v := by
  cases v
  · exact Grid.Wide.allLayers
  · exact Grid.Short.allLayers
theorem reads : Bank.Reads v := by
  cases v
  · exact RelayOnly.reads
  · exact BalancedOnly.reads

def lines : Local.Lines v := Connection.lines (reads v) (Root.writers v)
def realization {n : Nat} (T : Tape.TM n) (q : Fin n) (x : List Bool) :
    Refine.Realization (Blocks.core v (layout v n T q) x) (Blocks.init T q x) :=
  Local.realization (lines v) (rom T q) x
theorem realizes : Transfer.Realizes v (layout v) :=
  fun _ T q x => ⟨realization v T q x⟩
theorem simulates : Transfer.SimulatesWith v (layout v) :=
  Transfer.transfer (realizes v)
theorem relay : Standard.Simulates (layout .relay) := RelayOnly.simulates
theorem balanced : Transfer.SimulatesWith .balanced (layout .balanced) :=
  BalancedOnly.simulates
theorem source {n : Nat} (T : Tape.TM n) (q : Fin n) (x : List Bool) :
    BinaryLift.Source (machine v (rom T q) x) (LogProof.Result T (Contract.input q x)) := by
  rw [← exactSeed v n T q x]
  exact Transfer.seeded (simulates v) n T q x

theorem graph {n : Nat} (T : Tape.TM n) (q : Fin n) (x y : List Bool) :
    Root.ContractOf (machine v (rom T q) x) (LogProof.Result T (Contract.input q x)) y :=
  Root.graph (reads v) T q x y

theorem partrec (f : Standard.Words →. Standard.Words) :
    Partrec f ↔ Transfer.implements v (layout v) f :=
  Transfer.equivalence (simulates v) f
theorem original (f : Standard.Words →. Standard.Words) :
    Partrec f ↔ Standard.realizes (layout .relay) f :=
  Standard.equivalence relay f

#print axioms Relay.Certificate.finite
#print axioms Relay.Certificate.reads
#print axioms Relay.Certificate.lines
#print axioms Relay.Certificate.realization
#print axioms Relay.Certificate.realizes
#print axioms Relay.Certificate.simulates
#print axioms Relay.Certificate.relay
#print axioms Relay.Certificate.balanced
#print axioms Relay.Certificate.source
#print axioms Relay.Certificate.graph
#print axioms Relay.Certificate.partrec
#print axioms Relay.Certificate.original
end Relay.Certificate
