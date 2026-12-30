import RelayGrid

namespace Relay.Grid.Wide
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Physical position 18, tag 30
theorem line18 : Paid .relay 18 :=
  redeem .relay 18 [2994,2802,2798,2790,2800,0,21,25,33,37,41,51,55,59,67,71,75,87,91,95,103,107,111,121,125,129,137,141,145,2935,2931,629,633,639,643,647,657,661,667,671,675,687,691,697,701,705,0,719,725,0,733,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 19, tag 31
theorem line19 : Paid .relay 19 :=
  redeem .relay 19 [2748,2556,2552,2544,2554,0,21,27,31,39,43,49,53,63,67,73,77,85,89,95,99,103,107,111,115,119,123,127,131,135,139,143,147,151,155,159,163,167,171,175,179,183,187,2679,2685,463,0,471,479,0,487,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 20, tag 32
theorem line20 : Paid .relay 20 :=
  redeem .relay 20 [3108,2920,2908,2902,2910,0,23,27,35,39,43,53,57,61,69,73,77,81,95,99,103,111,115,119,129,133,137,145,149,153,157,3045,3041,617,621,627,631,639,643,649,653,657,669,673,679,683,0,695,701,0,709,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 21, tag 62
theorem line21 : Paid .relay 21 :=
  redeem .relay 21 [3084,2896,2884,2878,2886,0,23,27,35,39,43,47,59,63,67,75,79,83,87,101,105,109,117,121,125,129,141,145,149,157,161,165,169,3021,3017,603,607,613,617,625,629,635,639,649,653,659,0,671,675,0,685,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Relay.Grid.Wide.line18
#print axioms Relay.Grid.Wide.line19
#print axioms Relay.Grid.Wide.line20
#print axioms Relay.Grid.Wide.line21
end Relay.Grid.Wide
