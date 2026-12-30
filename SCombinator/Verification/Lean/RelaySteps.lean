import RelayArcs

namespace Relay.Steps
open Relay.Arcs Relay.Table
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

theorem r0_1_10 : Covered 1 10 0 rule0 := by
  intro x y z p q h Q k
  cases p <;> cases x <;> rfl'
theorem r2_10_2 : Covered 10 2 0 rule2 := by
  intro x y z p q h Q k
  cases x <;> rfl'
theorem r6_2_2 : Covered 2 2 0 rule6 := by
  intro x y z p q h Q k
  cases x <;> cases y <;> cases z <;> rfl'
theorem r9_2_2 : Covered 2 2 0 rule9 := by
  intro x y z p q h Q k
  cases x <;> cases y <;> cases z <;> rfl'
theorem r13_2_2 : Covered 2 2 0 rule13 := by
  intro x y z p q h Q k
  cases x <;> cases y <;> cases z <;> rfl'
theorem r17_2_2 : Covered 2 2 0 rule17 := by
  intro x y z p q h Q k
  cases x <;> cases y <;> cases z <;> rfl'
theorem r25_2_2 : Covered 2 2 0 rule25 := by
  intro x y z p q h Q k
  cases y <;> cases x <;> cases z <;> rfl'
theorem r28_2_2 : Covered 2 2 0 rule28 := by
  intro x y z p q h Q k
  cases y <;> cases p <;> cases x <;> cases z <;> rfl'
theorem r33_2_6 : Covered 2 6 0 rule33 := by
  intro x y z p q h Q k
  cases h <;> cases y <;> cases z <;> rfl'
theorem r35_2_7 : Covered 2 7 0 rule35 := by
  intro x y z p q h Q k
  cases q <;> cases x <;> cases z <;> rfl'
theorem r6_2_7 : Covered 2 7 0 rule6 := by
  intro x y z p q h Q k
  cases x <;> cases y <;> cases z <;> rfl'
theorem r28_2_7 : Covered 2 7 0 rule28 := by
  intro x y z p q h Q k
  cases y <;> cases p <;> cases x <;> cases z <;> rfl'
theorem r7_3_3 : Covered 3 3 0 rule7 := by
  intro x y z p q h Q k
  cases x <;> cases y <;> cases z <;> rfl'
theorem r11_3_3 : Covered 3 3 0 rule11 := by
  intro x y z p q h Q k
  cases x <;> cases y <;> cases z <;> rfl'
theorem r15_3_3 : Covered 3 3 0 rule15 := by
  intro x y z p q h Q k
  cases x <;> cases y <;> cases z <;> rfl'
theorem r19_3_3 : Covered 3 3 0 rule19 := by
  intro x y z p q h Q k
  cases x <;> cases y <;> cases z <;> rfl'
theorem r21_3_3 : Covered 3 3 0 rule21 := by
  intro x y z p q h Q k
  cases q <;> cases x <;> cases z <;> rfl'
theorem r23_3_3 : Covered 3 3 0 rule23 := by
  intro x y z p q h Q k
  cases h <;> cases y <;> cases z <;> rfl'
theorem r26_3_3 : Covered 3 3 0 rule26 := by
  intro x y z p q h Q k
  cases y <;> cases x <;> cases z <;> rfl'
theorem r29_3_3 : Covered 3 3 0 rule29 := by
  intro x y z p q h Q k
  cases y <;> cases p <;> cases x <;> cases z <;> rfl'
theorem r38_3_3 : Covered 3 3 0 rule38 := by
  intro x y z p q h Q k
  cases x <;> cases z <;> cases y <;> rfl'
theorem r32_3_5 : Covered 3 5 0 rule32 := by
  intro x y z p q h Q k
  cases p <;> cases x <;> rfl'
theorem r8_4_4 : Covered 4 4 0 rule8 := by
  intro x y z p q h Q k
  cases x <;> cases y <;> cases z <;> rfl'
theorem r12_4_4 : Covered 4 4 0 rule12 := by
  intro x y z p q h Q k
  cases x <;> cases y <;> cases z <;> rfl'
theorem r16_4_4 : Covered 4 4 0 rule16 := by
  intro x y z p q h Q k
  cases x <;> cases y <;> cases z <;> rfl'
theorem r20_4_4 : Covered 4 4 0 rule20 := by
  intro x y z p q h Q k
  cases x <;> cases y <;> cases z <;> rfl'
theorem r22_4_4 : Covered 4 4 0 rule22 := by
  intro x y z p q h Q k
  cases q <;> cases x <;> cases z <;> rfl'
theorem r24_4_4 : Covered 4 4 0 rule24 := by
  intro x y z p q h Q k
  cases h <;> cases y <;> cases z <;> rfl'
theorem r27_4_4 : Covered 4 4 0 rule27 := by
  intro x y z p q h Q k
  cases y <;> cases x <;> cases z <;> rfl'
theorem r30_4_4 : Covered 4 4 0 rule30 := by
  intro x y z p q h Q k
  cases y <;> cases p <;> cases x <;> cases z <;> rfl'
theorem r39_4_4 : Covered 4 4 0 rule39 := by
  intro x y z p q h Q k
  cases x <;> cases z <;> cases y <;> rfl'
theorem r5_2_9 : Covered 2 9 0 rule5 := by
  intro x y z p q h Q k
  cases h <;> cases x <;> cases y <;> rfl'
theorem r5_3_9 : Covered 3 9 0 rule5 := by
  intro x y z p q h Q k
  cases h <;> cases x <;> cases y <;> rfl'
theorem r5_4_9 : Covered 4 9 0 rule5 := by
  intro x y z p q h Q k
  cases h <;> cases x <;> cases y <;> rfl'
theorem r10_5_5 : Covered 5 5 0 rule10 := by
  intro x y z p q h Q k
  cases x <;> cases y <;> cases p <;> cases z <;> rfl'
theorem r14_5_5 : Covered 5 5 0 rule14 := by
  intro x y z p q h Q k
  cases x <;> cases y <;> cases p <;> cases z <;> rfl'
theorem r34_5_6 : Covered 5 6 0 rule34 := by
  intro x y z p q h Q k
  cases h <;> cases y <;> cases p <;> cases z <;> rfl'
theorem r36_6_9 : Covered 6 9 0 rule36 := by
  intro x y z p q h Q k
  cases h <;> cases x <;> rfl'
theorem r37_6_9 : Covered 6 9 0 rule37 := by
  intro x y z p q h Q k
  cases h <;> cases x <;> rfl'
theorem r31_7_8 : Covered 7 8 0 rule31 := by
  intro x y z p q h Q k
  cases Q <;> cases h <;> cases q <;> cases x <;> rfl'
theorem r1_8_9 : Covered 8 9 0 rule1 := by
  intro x y z p q h Q k
  cases x <;> cases h <;> cases k <;> rfl'
theorem r2_8_2 : Covered 8 2 0 rule2 := by
  intro x y z p q h Q k
  cases x <;> rfl'
theorem r3_8_3 : Covered 8 3 0 rule3 := by
  intro x y z p q h Q k
  cases x <;> rfl'
theorem r4_8_4 : Covered 8 4 0 rule4 := by
  intro x y z p q h Q k
  cases x <;> rfl'
theorem r1_9_9 : Covered 9 9 0 rule1 := by
  intro x y z p q h Q k
  cases x <;> cases h <;> cases k <;> rfl'
theorem r2_9_2 : Covered 9 2 0 rule2 := by
  intro x y z p q h Q k
  cases x <;> rfl'
theorem r3_9_3 : Covered 9 3 0 rule3 := by
  intro x y z p q h Q k
  cases x <;> rfl'
theorem r4_9_4 : Covered 9 4 0 rule4 := by
  intro x y z p q h Q k
  cases x <;> rfl'

#print axioms Relay.Steps.r0_1_10
#print axioms Relay.Steps.r2_10_2
#print axioms Relay.Steps.r6_2_2
#print axioms Relay.Steps.r9_2_2
#print axioms Relay.Steps.r13_2_2
#print axioms Relay.Steps.r17_2_2
#print axioms Relay.Steps.r25_2_2
#print axioms Relay.Steps.r28_2_2
#print axioms Relay.Steps.r33_2_6
#print axioms Relay.Steps.r35_2_7
#print axioms Relay.Steps.r6_2_7
#print axioms Relay.Steps.r28_2_7
#print axioms Relay.Steps.r7_3_3
#print axioms Relay.Steps.r11_3_3
#print axioms Relay.Steps.r15_3_3
#print axioms Relay.Steps.r19_3_3
#print axioms Relay.Steps.r21_3_3
#print axioms Relay.Steps.r23_3_3
#print axioms Relay.Steps.r26_3_3
#print axioms Relay.Steps.r29_3_3
#print axioms Relay.Steps.r38_3_3
#print axioms Relay.Steps.r32_3_5
#print axioms Relay.Steps.r8_4_4
#print axioms Relay.Steps.r12_4_4
#print axioms Relay.Steps.r16_4_4
#print axioms Relay.Steps.r20_4_4
#print axioms Relay.Steps.r22_4_4
#print axioms Relay.Steps.r24_4_4
#print axioms Relay.Steps.r27_4_4
#print axioms Relay.Steps.r30_4_4
#print axioms Relay.Steps.r39_4_4
#print axioms Relay.Steps.r5_2_9
#print axioms Relay.Steps.r5_3_9
#print axioms Relay.Steps.r5_4_9
#print axioms Relay.Steps.r10_5_5
#print axioms Relay.Steps.r14_5_5
#print axioms Relay.Steps.r34_5_6
#print axioms Relay.Steps.r36_6_9
#print axioms Relay.Steps.r37_6_9
#print axioms Relay.Steps.r31_7_8
#print axioms Relay.Steps.r1_8_9
#print axioms Relay.Steps.r2_8_2
#print axioms Relay.Steps.r3_8_3
#print axioms Relay.Steps.r4_8_4
#print axioms Relay.Steps.r1_9_9
#print axioms Relay.Steps.r2_9_2
#print axioms Relay.Steps.r3_9_3
#print axioms Relay.Steps.r4_9_4
end Relay.Steps
