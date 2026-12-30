import RelayGrid

namespace Relay.Grid.Wide
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Physical position 30, tag 43
theorem line30 : Paid .relay 30 :=
  redeem .relay 30 [3400,3560,3376,3356,3344,0,23,29,33,41,45,51,55,65,69,75,79,87,91,97,101,113,117,123,127,135,139,145,149,159,163,169,173,181,185,191,195,199,3509,3505,751,755,759,767,771,775,0,789,793,0,805,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 31, tag 44
theorem line31 : Paid .relay 31 :=
  redeem .relay 31 [3400,3560,3376,3356,3344,0,23,29,33,41,45,51,55,65,69,75,79,87,91,97,101,113,117,123,127,135,139,145,149,159,163,169,173,181,185,191,195,199,3509,3505,751,755,759,767,771,775,0,789,793,0,805,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 32, tag 42
theorem line32 : Paid .relay 32 :=
  redeem .relay 32 [3380,3540,3346,3336,3324,0,23,29,33,41,45,51,55,65,69,75,79,87,91,97,101,113,117,123,127,135,139,145,149,159,163,169,173,181,185,191,195,199,3489,3485,751,755,759,767,771,775,0,789,793,0,805,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 33, tag 45
theorem line33 : Paid .relay 33 :=
  redeem .relay 33 [3112,2914,2916,2910,2922,0,23,27,35,39,43,53,57,61,69,73,77,81,95,99,103,111,115,119,129,133,137,145,149,153,157,161,165,169,173,177,181,185,189,193,3057,3053,541,545,551,555,0,569,573,0,583,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Relay.Grid.Wide.line30
#print axioms Relay.Grid.Wide.line31
#print axioms Relay.Grid.Wide.line32
#print axioms Relay.Grid.Wide.line33
end Relay.Grid.Wide
