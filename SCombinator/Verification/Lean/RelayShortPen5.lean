import RelayInvoice

namespace Relay.Invoice.Short
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Address 30, tag 43
theorem pay30 : Claim .balanced 30 :=
  redeem .balanced 30 3465 (by constructor <;> rfl')
-- Address 31, tag 44
theorem pay31 : Claim .balanced 31 :=
  redeem .balanced 31 3527 (by constructor <;> rfl')
-- Address 32, tag 42
theorem pay32 : Claim .balanced 32 :=
  redeem .balanced 32 3425 (by constructor <;> rfl')
-- Address 33, tag 45
theorem pay33 : Claim .balanced 33 :=
  redeem .balanced 33 3073 (by constructor <;> rfl')
-- Address 34, tag 46
theorem pay34 : Claim .balanced 34 :=
  redeem .balanced 34 3802 (by constructor <;> rfl')
-- Address 35, tag 47
theorem pay35 : Claim .balanced 35 :=
  redeem .balanced 35 3662 (by constructor <;> rfl')
-- Address 36, tag 48
theorem pay36 : Claim .balanced 36 :=
  redeem .balanced 36 3786 (by constructor <;> rfl')

#print axioms Relay.Invoice.Short.pay30
#print axioms Relay.Invoice.Short.pay31
#print axioms Relay.Invoice.Short.pay32
#print axioms Relay.Invoice.Short.pay33
#print axioms Relay.Invoice.Short.pay34
#print axioms Relay.Invoice.Short.pay35
#print axioms Relay.Invoice.Short.pay36
end Relay.Invoice.Short
