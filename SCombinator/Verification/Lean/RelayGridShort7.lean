import RelayGrid

namespace Relay.Grid.Short
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Physical position 26, tag 37
theorem line26 : Paid .balanced 26 :=
  redeem .balanced 26 [3530,3516,3348,3342,3350,0,25,29,37,41,45,49,61,65,69,77,81,85,89,93,109,113,117,125,129,133,137,149,153,157,165,169,173,177,181,3485,3491,3481,814,818,822,830,834,838,842,854,0,862,870,0,878,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 27, tag 38
theorem line27 : Paid .balanced 27 :=
  redeem .balanced 27 [3780,3589,3729,3557,3553,0,23,29,33,41,45,51,55,65,69,75,79,87,91,97,101,113,117,123,127,135,139,145,149,159,163,169,173,181,185,191,195,199,3718,3714,751,755,759,767,771,775,0,789,793,0,805,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 28, tag 39
theorem line28 : Paid .balanced 28 :=
  redeem .balanced 28 [3592,3609,3410,3404,3412,0,25,29,37,41,45,49,61,65,69,77,81,85,89,93,109,113,117,125,129,133,137,149,153,157,165,169,173,177,181,3547,3553,3543,814,818,822,830,834,838,842,854,0,862,870,0,878,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 29, tag 40
theorem line29 : Paid .balanced 29 :=
  redeem .balanced 29 [3842,3651,3822,3619,3615,0,23,29,33,41,45,51,55,65,69,75,79,87,91,97,101,113,117,123,127,135,139,145,149,159,163,169,173,181,185,191,195,199,3780,3776,751,755,759,767,771,775,0,789,793,0,805,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Relay.Grid.Short.line26
#print axioms Relay.Grid.Short.line27
#print axioms Relay.Grid.Short.line28
#print axioms Relay.Grid.Short.line29
end Relay.Grid.Short
