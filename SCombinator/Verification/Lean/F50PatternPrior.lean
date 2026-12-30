import F50PatternWindow

namespace Fixed50.WindowProof

theorem prior : Gives (Relay.Product.read Relay.Product.small 1) := by
  intro w o h i
  exact (Relay.Envelope.prefixes h i).1

#print axioms Fixed50.WindowProof.prior
end Fixed50.WindowProof
