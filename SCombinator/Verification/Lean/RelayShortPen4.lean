import RelayInvoice

namespace Relay.Invoice.Short
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Address 23, tag 63
theorem pay23 : Claim .balanced 23 :=
  redeem .balanced 23 2929 (by constructor <;> rfl')
-- Address 24, tag 35
theorem pay24 : Claim .balanced 24 :=
  redeem .balanced 24 2975 (by constructor <;> rfl')
-- Address 25, tag 36
theorem pay25 : Claim .balanced 25 :=
  redeem .balanced 25 3025 (by constructor <;> rfl')
-- Address 26, tag 37
theorem pay26 : Claim .balanced 26 :=
  redeem .balanced 26 3525 (by constructor <;> rfl')
-- Address 27, tag 38
theorem pay27 : Claim .balanced 27 :=
  redeem .balanced 27 3724 (by constructor <;> rfl')
-- Address 28, tag 39
theorem pay28 : Claim .balanced 28 :=
  redeem .balanced 28 3587 (by constructor <;> rfl')
-- Address 29, tag 40
theorem pay29 : Claim .balanced 29 :=
  redeem .balanced 29 3786 (by constructor <;> rfl')

#print axioms Relay.Invoice.Short.pay23
#print axioms Relay.Invoice.Short.pay24
#print axioms Relay.Invoice.Short.pay25
#print axioms Relay.Invoice.Short.pay26
#print axioms Relay.Invoice.Short.pay27
#print axioms Relay.Invoice.Short.pay28
#print axioms Relay.Invoice.Short.pay29
end Relay.Invoice.Short
