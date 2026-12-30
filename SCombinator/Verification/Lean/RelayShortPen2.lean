import RelayInvoice

namespace Relay.Invoice.Short
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Address 9, tag 21
theorem pay9 : Claim .balanced 9 :=
  redeem .balanced 9 3798 (by constructor <;> rfl')
-- Address 10, tag 28
theorem pay10 : Claim .balanced 10 :=
  redeem .balanced 10 3217 (by constructor <;> rfl')
-- Address 11, tag 29
theorem pay11 : Claim .balanced 11 :=
  redeem .balanced 11 3279 (by constructor <;> rfl')
-- Address 12, tag 10
theorem pay12 : Claim .balanced 12 :=
  redeem .balanced 12 2636 (by constructor <;> rfl')
-- Address 13, tag 17
theorem pay13 : Claim .balanced 13 :=
  redeem .balanced 13 2506 (by constructor <;> rfl')
-- Address 14, tag 18
theorem pay14 : Claim .balanced 14 :=
  redeem .balanced 14 2498 (by constructor <;> rfl')
-- Address 15, tag 6
theorem pay15 : Claim .balanced 15 :=
  redeem .balanced 15 2710 (by constructor <;> rfl')

#print axioms Relay.Invoice.Short.pay9
#print axioms Relay.Invoice.Short.pay10
#print axioms Relay.Invoice.Short.pay11
#print axioms Relay.Invoice.Short.pay12
#print axioms Relay.Invoice.Short.pay13
#print axioms Relay.Invoice.Short.pay14
#print axioms Relay.Invoice.Short.pay15
end Relay.Invoice.Short
