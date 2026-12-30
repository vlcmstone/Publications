import RelayGrid

namespace Relay.Grid.Short
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Physical position 30, tag 43
theorem line30 : Paid .balanced 30 :=
  redeem .balanced 30 [3340,3470,3316,3296,3284,0,23,29,33,41,45,51,55,65,69,75,79,87,91,97,101,113,117,123,127,135,139,145,149,159,163,169,173,181,185,191,195,199,3449,3445,751,755,759,767,771,775,0,789,793,0,805,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 31, tag 44
theorem line31 : Paid .balanced 31 :=
  redeem .balanced 31 [3402,3563,3378,3358,3346,0,23,29,33,41,45,51,55,65,69,75,79,87,91,97,101,113,117,123,127,135,139,145,149,159,163,169,173,181,185,191,195,199,3511,3507,751,755,759,767,771,775,0,789,793,0,805,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 32, tag 42
theorem line32 : Paid .balanced 32 :=
  redeem .balanced 32 [3320,3450,3286,3276,3264,0,23,29,33,41,45,51,55,65,69,75,79,87,91,97,101,113,117,123,127,135,139,145,149,159,163,169,173,181,185,191,195,199,3429,3425,751,755,759,767,771,775,0,789,793,0,805,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 33, tag 45
theorem line33 : Paid .balanced 33 :=
  redeem .balanced 33 [3022,2854,2856,2850,2862,0,23,27,35,39,43,53,57,61,69,73,77,81,95,99,103,111,115,119,129,133,137,145,149,153,157,161,165,169,173,177,181,185,189,193,2997,2993,541,545,551,555,0,569,573,0,583,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Relay.Grid.Short.line30
#print axioms Relay.Grid.Short.line31
#print axioms Relay.Grid.Short.line32
#print axioms Relay.Grid.Short.line33
end Relay.Grid.Short
