import RelayInvoice

namespace Relay.Invoice.Short
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

-- Address 1, tag 51
theorem pay1 : Claim .balanced 1 :=
  redeem .balanced 1 3530 (by constructor <;> rfl')

#print axioms Relay.Invoice.Short.pay1
end Relay.Invoice.Short
