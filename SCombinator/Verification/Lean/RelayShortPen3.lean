import RelayInvoice

namespace Relay.Invoice.Short
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Address 16, tag 7
theorem pay16 : Claim .balanced 16 :=
  redeem .balanced 16 2772 (by constructor <;> rfl')
-- Address 17, tag 8
theorem pay17 : Claim .balanced 17 :=
  redeem .balanced 17 3606 (by constructor <;> rfl')
-- Address 18, tag 30
theorem pay18 : Claim .balanced 18 :=
  redeem .balanced 18 2855 (by constructor <;> rfl')
-- Address 19, tag 31
theorem pay19 : Claim .balanced 19 :=
  redeem .balanced 19 2755 (by constructor <;> rfl')
-- Address 20, tag 32
theorem pay20 : Claim .balanced 20 :=
  redeem .balanced 20 2993 (by constructor <;> rfl')
-- Address 21, tag 62
theorem pay21 : Claim .balanced 21 :=
  redeem .balanced 21 2969 (by constructor <;> rfl')
-- Address 22, tag 33
theorem pay22 : Claim .balanced 22 :=
  redeem .balanced 22 2953 (by constructor <;> rfl')

#print axioms Relay.Invoice.Short.pay16
#print axioms Relay.Invoice.Short.pay17
#print axioms Relay.Invoice.Short.pay18
#print axioms Relay.Invoice.Short.pay19
#print axioms Relay.Invoice.Short.pay20
#print axioms Relay.Invoice.Short.pay21
#print axioms Relay.Invoice.Short.pay22
end Relay.Invoice.Short
