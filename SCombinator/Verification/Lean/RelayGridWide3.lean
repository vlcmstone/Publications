import RelayGrid

namespace Relay.Grid.Wide
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Physical position 10, tag 28
theorem line10 : Paid .relay 10 :=
  redeem .relay 10 [3256,3058,3056,3050,3058,0,17,23,27,35,39,45,49,3193,3189,723,727,731,739,743,747,757,761,765,773,777,781,785,789,793,797,801,805,809,813,817,821,825,829,833,837,841,845,849,853,857,0,865,869,0,877,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 11, tag 29
theorem line11 : Paid .relay 11 :=
  redeem .relay 11 [3256,3058,3056,3050,3058,0,17,23,27,35,39,45,49,3193,3189,723,727,731,739,743,747,757,761,765,773,777,781,785,789,793,797,801,805,809,813,817,821,825,829,833,837,841,845,849,853,857,0,865,869,0,877,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 12, tag 10
theorem line12 : Paid .relay 12 :=
  redeem .relay 12 [2495,2489,2487,2481,2483,0,21,25,33,37,41,51,55,59,67,71,75,79,2604,2600,539,543,547,555,559,563,573,577,581,589,593,597,601,615,619,623,631,635,639,649,653,657,665,669,673,677,0,685,689,0,697,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 13, tag 17
theorem line13 : Paid .relay 13 :=
  redeem .relay 13 [2395,2385,2381,2373,2373,0,21,25,33,37,41,51,55,59,67,71,75,79,2504,2500,539,543,547,555,559,563,573,577,581,589,593,597,601,615,619,623,631,635,639,649,653,657,665,669,673,677,0,685,689,0,697,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Relay.Grid.Wide.line10
#print axioms Relay.Grid.Wide.line11
#print axioms Relay.Grid.Wide.line12
#print axioms Relay.Grid.Wide.line13
end Relay.Grid.Wide
