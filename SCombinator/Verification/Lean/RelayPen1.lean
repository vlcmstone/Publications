import RelayInvoice

namespace Relay.Invoice.Wide
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Address 2, tag 52
theorem pay2 : Claim .relay 2 :=
  redeem .relay 2 3590 (by constructor <;> rfl')
-- Address 3, tag 11
theorem pay3 : Claim .relay 3 :=
  redeem .relay 3 3828 (by constructor <;> rfl')
-- Address 4, tag 12
theorem pay4 : Claim .relay 4 :=
  redeem .relay 4 2583 (by constructor <;> rfl')
-- Address 5, tag 13
theorem pay5 : Claim .relay 5 :=
  redeem .relay 5 3055 (by constructor <;> rfl')
-- Address 6, tag 14
theorem pay6 : Claim .relay 6 :=
  redeem .relay 6 3127 (by constructor <;> rfl')
-- Address 7, tag 15
theorem pay7 : Claim .relay 7 :=
  redeem .relay 7 2806 (by constructor <;> rfl')
-- Address 8, tag 20
theorem pay8 : Claim .relay 8 :=
  redeem .relay 8 3245 (by constructor <;> rfl')

#print axioms Relay.Invoice.Wide.pay2
#print axioms Relay.Invoice.Wide.pay3
#print axioms Relay.Invoice.Wide.pay4
#print axioms Relay.Invoice.Wide.pay5
#print axioms Relay.Invoice.Wide.pay6
#print axioms Relay.Invoice.Wide.pay7
#print axioms Relay.Invoice.Wide.pay8
end Relay.Invoice.Wide
