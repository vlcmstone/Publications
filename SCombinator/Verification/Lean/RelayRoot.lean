import RelayConnection
import RelayPens
import RelayShortPens

/- This root still requires Reads for every legal physical history.
   The two closed writer families are separate kernel obligations. -/
namespace Relay.Root
open Bare Bare.Tree Compile Blocks Bank
open Beacon (On Fair rounds Answer)
open BareEvent (flat)
open Free (Path)
open Interfaces (stream fast)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {v : Version}
theorem writers (v : Version) : Writes v := by
  cases v
  · exact Invoice.Wide.writes
  · exact Invoice.Short.writes
theorem simulates (r : Reads v) : Transfer.SimulatesWith v (layout v) :=
  Connection.simulates r (writers v)
theorem relay (r : Reads .relay) : Standard.Simulates (layout .relay) :=
  simulates r
theorem balanced (r : Reads .balanced) : Transfer.SimulatesWith .balanced (layout .balanced) :=
  simulates r
theorem partrec (r : Reads v) (f : Standard.Words →. Standard.Words) :
    Partrec f ↔ Transfer.implements v (layout v) f :=
  Transfer.equivalence (simulates r) f

def ContractOf (a : Tree) (R : List Bool → Prop) (y : List Bool) :=
  (R y ↔ Answer orbit a y) ∧ (R y ↔ Answer LeftmostH.iter a y) ∧
  (R y ↔ ∃ z, Path a z ∧ On z ∧ stream z=y) ∧
  (∀ z t, Path a z → On z → Path z t → On t ∧ stream t=stream z ∧ R (stream z)) ∧
  (∀ z, Path a z → (flat z ↔ fast z = true) ∧ (flat z → On z)) ∧
  (∀ z b c, Path a z → flat z → H z = some b → Path b c → ¬ flat c) ∧
  (R y ↔ ∃ i t, orbit a i = some t ∧ LeftmostH.iter a i = some t ∧
    flat t ∧ On t ∧ stream t = y ∧
    (∀ j, j<i → ∀ u, (orbit a j = some u ∨ LeftmostH.iter a j = some u) → ¬ On u) ∧
    (∀ j u, (orbit a j = some u ∨ LeftmostH.iter a j = some u) → flat u → i=j ∧ t=u)) ∧
  (∀ f : Nat → Tree, f 0 = a → Fair f →
    (R y ↔ ∃ j, ∀ k, j ≤ k → On (f k) ∧ stream (f k)=y)) ∧
  (R y ↔ ∃ j, ∀ k, j ≤ k → On (rounds a k) ∧ stream (rounds a k)=y)

theorem graph (r : Reads v) {n : Nat} (T : Tape.TM n) (q : Fin n) (x y : List Bool) :
    ContractOf (machine v (rom T q) x) (LogProof.Result T (Contract.input q x)) y := by
  rw [← exactSeed v n T q x]
  have s := Transfer.seeded (simulates r) n T q x
  obtain ⟨h,l,e,g⟩ := BinaryLift.functional s y
  obtain ⟨a,b,c⟩ := BinaryLift.first s y
  exact ⟨h,l,e,g,a,b,c,BinaryLift.eventual s y,BinaryLift.parallel s y⟩

#print axioms Relay.Root.writers
#print axioms Relay.Root.simulates
#print axioms Relay.Root.relay
#print axioms Relay.Root.balanced
#print axioms Relay.Root.partrec
#print axioms Relay.Root.graph
end Relay.Root
