import RelayInvoice

namespace Relay.Invoice.Wide
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Address 30, tag 43
theorem pay30 : Claim .relay 30 :=
  redeem .relay 30 3525 (by constructor <;> rfl')
-- Address 31, tag 44
theorem pay31 : Claim .relay 31 :=
  redeem .relay 31 3525 (by constructor <;> rfl')
-- Address 32, tag 42
theorem pay32 : Claim .relay 32 :=
  redeem .relay 32 3485 (by constructor <;> rfl')
-- Address 33, tag 45
theorem pay33 : Claim .relay 33 :=
  redeem .relay 33 3133 (by constructor <;> rfl')
-- Address 34, tag 46
theorem pay34 : Claim .relay 34 :=
  redeem .relay 34 3800 (by constructor <;> rfl')
-- Address 35, tag 47
theorem pay35 : Claim .relay 35 :=
  redeem .relay 35 3782 (by constructor <;> rfl')
-- Address 36, tag 48
theorem pay36 : Claim .relay 36 :=
  redeem .relay 36 3782 (by constructor <;> rfl')

#print axioms Relay.Invoice.Wide.pay30
#print axioms Relay.Invoice.Wide.pay31
#print axioms Relay.Invoice.Wide.pay32
#print axioms Relay.Invoice.Wide.pay33
#print axioms Relay.Invoice.Wide.pay34
#print axioms Relay.Invoice.Wide.pay35
#print axioms Relay.Invoice.Wide.pay36
end Relay.Invoice.Wide
