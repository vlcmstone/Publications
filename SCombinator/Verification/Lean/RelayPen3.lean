import RelayInvoice

namespace Relay.Invoice.Wide
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Address 16, tag 7
theorem pay16 : Claim .relay 16 :=
  redeem .relay 16 2770 (by constructor <;> rfl')
-- Address 17, tag 8
theorem pay17 : Claim .relay 17 :=
  redeem .relay 17 3666 (by constructor <;> rfl')
-- Address 18, tag 30
theorem pay18 : Claim .relay 18 :=
  redeem .relay 18 2915 (by constructor <;> rfl')
-- Address 19, tag 31
theorem pay19 : Claim .relay 19 :=
  redeem .relay 19 2753 (by constructor <;> rfl')
-- Address 20, tag 32
theorem pay20 : Claim .relay 20 :=
  redeem .relay 20 3053 (by constructor <;> rfl')
-- Address 21, tag 62
theorem pay21 : Claim .relay 21 :=
  redeem .relay 21 3029 (by constructor <;> rfl')
-- Address 22, tag 33
theorem pay22 : Claim .relay 22 :=
  redeem .relay 22 3013 (by constructor <;> rfl')

#print axioms Relay.Invoice.Wide.pay16
#print axioms Relay.Invoice.Wide.pay17
#print axioms Relay.Invoice.Wide.pay18
#print axioms Relay.Invoice.Wide.pay19
#print axioms Relay.Invoice.Wide.pay20
#print axioms Relay.Invoice.Wide.pay21
#print axioms Relay.Invoice.Wide.pay22
end Relay.Invoice.Wide
