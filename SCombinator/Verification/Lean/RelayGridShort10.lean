import RelayGrid

namespace Relay.Grid.Short
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Physical position 38, tag 53
theorem line38 : Paid .balanced 38 :=
  redeem .balanced 38 [2057,2051,2049,2043,2041,0,29,35,39,43,53,57,63,67,71,75,89,93,99,103,107,117,121,127,131,135,139,143,161,165,171,175,179,189,193,199,203,207,211,225,229,235,239,243,253,257,0,267,271,0,279,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 39, tag 54
theorem line39 : Paid .balanced 39 :=
  redeem .balanced 39 [2149,2153,2141,2135,2133,0,19,25,29,33,43,47,53,57,61,65,69,73,77,81,85,89,93,97,101,105,109,113,117,121,125,129,133,137,141,145,149,153,157,161,165,169,173,177,181,2272,0,2262,341,0,351,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 40, tag 55
theorem line40 : Paid .balanced 40 :=
  redeem .balanced 40 [1997,1997,1993,1985,1985,0,19,23,31,35,39,43,47,51,55,59,63,67,71,75,79,83,87,91,95,99,103,107,111,115,119,123,127,131,135,139,143,147,151,155,159,163,167,171,175,179,0,187,2110,0,2106,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 42, tag 57
theorem line42 : Paid .balanced 42 :=
  redeem .balanced 42 [1947,1947,1943,1935,1935,0,29,35,39,43,53,57,63,67,71,75,89,93,99,103,107,117,121,127,131,135,139,143,161,165,171,175,179,189,193,199,203,207,211,225,229,235,239,243,253,257,0,267,271,0,279,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Relay.Grid.Short.line38
#print axioms Relay.Grid.Short.line39
#print axioms Relay.Grid.Short.line40
#print axioms Relay.Grid.Short.line42
end Relay.Grid.Short
