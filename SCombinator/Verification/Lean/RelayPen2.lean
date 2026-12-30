import RelayInvoice

namespace Relay.Invoice.Wide
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Address 9, tag 21
theorem pay9 : Claim .relay 9 :=
  redeem .relay 9 3796 (by constructor <;> rfl')
-- Address 10, tag 28
theorem pay10 : Claim .relay 10 :=
  redeem .relay 10 3277 (by constructor <;> rfl')
-- Address 11, tag 29
theorem pay11 : Claim .relay 11 :=
  redeem .relay 11 3277 (by constructor <;> rfl')
-- Address 12, tag 10
theorem pay12 : Claim .relay 12 :=
  redeem .relay 12 2636 (by constructor <;> rfl')
-- Address 13, tag 17
theorem pay13 : Claim .relay 13 :=
  redeem .relay 13 2506 (by constructor <;> rfl')
-- Address 14, tag 18
theorem pay14 : Claim .relay 14 :=
  redeem .relay 14 2498 (by constructor <;> rfl')
-- Address 15, tag 6
theorem pay15 : Claim .relay 15 :=
  redeem .relay 15 2770 (by constructor <;> rfl')

#print axioms Relay.Invoice.Wide.pay9
#print axioms Relay.Invoice.Wide.pay10
#print axioms Relay.Invoice.Wide.pay11
#print axioms Relay.Invoice.Wide.pay12
#print axioms Relay.Invoice.Wide.pay13
#print axioms Relay.Invoice.Wide.pay14
#print axioms Relay.Invoice.Wide.pay15
end Relay.Invoice.Wide
