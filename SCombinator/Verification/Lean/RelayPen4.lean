import RelayInvoice

namespace Relay.Invoice.Wide
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Address 23, tag 63
theorem pay23 : Claim .relay 23 :=
  redeem .relay 23 2989 (by constructor <;> rfl')
-- Address 24, tag 35
theorem pay24 : Claim .relay 24 :=
  redeem .relay 24 3035 (by constructor <;> rfl')
-- Address 25, tag 36
theorem pay25 : Claim .relay 25 :=
  redeem .relay 25 3023 (by constructor <;> rfl')
-- Address 26, tag 37
theorem pay26 : Claim .relay 26 :=
  redeem .relay 26 3645 (by constructor <;> rfl')
-- Address 27, tag 38
theorem pay27 : Claim .relay 27 :=
  redeem .relay 27 3782 (by constructor <;> rfl')
-- Address 28, tag 39
theorem pay28 : Claim .relay 28 :=
  redeem .relay 28 3645 (by constructor <;> rfl')
-- Address 29, tag 40
theorem pay29 : Claim .relay 29 :=
  redeem .relay 29 3782 (by constructor <;> rfl')

#print axioms Relay.Invoice.Wide.pay23
#print axioms Relay.Invoice.Wide.pay24
#print axioms Relay.Invoice.Wide.pay25
#print axioms Relay.Invoice.Wide.pay26
#print axioms Relay.Invoice.Wide.pay27
#print axioms Relay.Invoice.Wide.pay28
#print axioms Relay.Invoice.Wide.pay29
end Relay.Invoice.Wide
