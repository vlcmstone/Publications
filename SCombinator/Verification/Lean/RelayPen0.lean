import RelayInvoice

namespace Relay.Invoice.Wide
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

-- Address 1, tag 51
theorem pay1 : Claim .relay 1 :=
  redeem .relay 1 3590 (by constructor <;> rfl')

#print axioms Relay.Invoice.Wide.pay1
end Relay.Invoice.Wide
