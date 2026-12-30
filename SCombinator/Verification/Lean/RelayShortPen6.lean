import RelayInvoice

namespace Relay.Invoice.Short
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Address 37, tag 50
theorem pay37 : Claim .balanced 37 :=
  redeem .balanced 37 2640 (by constructor <;> rfl')
-- Address 38, tag 53
theorem pay38 : Claim .balanced 38 :=
  redeem .balanced 38 2110 (by constructor <;> rfl')
-- Address 39, tag 54
theorem pay39 : Claim .balanced 39 :=
  redeem .balanced 39 2406 (by constructor <;> rfl')
-- Address 40, tag 55
theorem pay40 : Claim .balanced 40 :=
  redeem .balanced 40 2222 (by constructor <;> rfl')
-- Address 42, tag 57
theorem pay42 : Claim .balanced 42 :=
  redeem .balanced 42 1980 (by constructor <;> rfl')
-- Address 43, tag 58
theorem pay43 : Claim .balanced 43 :=
  redeem .balanced 43 2404 (by constructor <;> rfl')
-- Address 45, tag 60
theorem pay45 : Claim .balanced 45 :=
  redeem .balanced 45 2404 (by constructor <;> rfl')

#print axioms Relay.Invoice.Short.pay37
#print axioms Relay.Invoice.Short.pay38
#print axioms Relay.Invoice.Short.pay39
#print axioms Relay.Invoice.Short.pay40
#print axioms Relay.Invoice.Short.pay42
#print axioms Relay.Invoice.Short.pay43
#print axioms Relay.Invoice.Short.pay45
end Relay.Invoice.Short
