import RelayInvoice

namespace Relay.Invoice.Wide
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Address 37, tag 50
theorem pay37 : Claim .relay 37 :=
  redeem .relay 37 2640 (by constructor <;> rfl')
-- Address 38, tag 53
theorem pay38 : Claim .relay 38 :=
  redeem .relay 38 2110 (by constructor <;> rfl')
-- Address 39, tag 54
theorem pay39 : Claim .relay 39 :=
  redeem .relay 39 2406 (by constructor <;> rfl')
-- Address 40, tag 55
theorem pay40 : Claim .relay 40 :=
  redeem .relay 40 2222 (by constructor <;> rfl')
-- Address 42, tag 57
theorem pay42 : Claim .relay 42 :=
  redeem .relay 42 1980 (by constructor <;> rfl')
-- Address 43, tag 58
theorem pay43 : Claim .relay 43 :=
  redeem .relay 43 2404 (by constructor <;> rfl')
-- Address 45, tag 60
theorem pay45 : Claim .relay 45 :=
  redeem .relay 45 2404 (by constructor <;> rfl')

#print axioms Relay.Invoice.Wide.pay37
#print axioms Relay.Invoice.Wide.pay38
#print axioms Relay.Invoice.Wide.pay39
#print axioms Relay.Invoice.Wide.pay40
#print axioms Relay.Invoice.Wide.pay42
#print axioms Relay.Invoice.Wide.pay43
#print axioms Relay.Invoice.Wide.pay45
end Relay.Invoice.Wide
