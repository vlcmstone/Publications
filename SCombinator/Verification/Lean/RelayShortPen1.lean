import RelayInvoice

namespace Relay.Invoice.Short
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Address 2, tag 52
theorem pay2 : Claim .balanced 2 :=
  redeem .balanced 2 3592 (by constructor <;> rfl')
-- Address 3, tag 11
theorem pay3 : Claim .balanced 3 :=
  redeem .balanced 3 3768 (by constructor <;> rfl')
-- Address 4, tag 12
theorem pay4 : Claim .balanced 4 :=
  redeem .balanced 4 2583 (by constructor <;> rfl')
-- Address 5, tag 13
theorem pay5 : Claim .balanced 5 :=
  redeem .balanced 5 2995 (by constructor <;> rfl')
-- Address 6, tag 14
theorem pay6 : Claim .balanced 6 :=
  redeem .balanced 6 3129 (by constructor <;> rfl')
-- Address 7, tag 15
theorem pay7 : Claim .balanced 7 :=
  redeem .balanced 7 2806 (by constructor <;> rfl')
-- Address 8, tag 20
theorem pay8 : Claim .balanced 8 :=
  redeem .balanced 8 3185 (by constructor <;> rfl')

#print axioms Relay.Invoice.Short.pay2
#print axioms Relay.Invoice.Short.pay3
#print axioms Relay.Invoice.Short.pay4
#print axioms Relay.Invoice.Short.pay5
#print axioms Relay.Invoice.Short.pay6
#print axioms Relay.Invoice.Short.pay7
#print axioms Relay.Invoice.Short.pay8
end Relay.Invoice.Short
