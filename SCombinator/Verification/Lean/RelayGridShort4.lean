import RelayGrid

namespace Relay.Grid.Short
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Physical position 14, tag 18
theorem line14 : Paid .balanced 14 :=
  redeem .balanced 14 [2405,2405,2401,2393,2393,0,21,27,31,39,43,49,53,57,69,73,79,83,91,95,101,105,109,2518,2514,607,611,617,621,625,635,639,645,649,653,657,671,675,681,685,689,699,703,709,713,717,0,725,729,0,737,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 15, tag 6
theorem line15 : Paid .balanced 15 :=
  redeem .balanced 15 [2617,2609,2607,2755,2597,0,21,27,31,39,43,49,53,63,67,73,77,85,89,95,99,103,2728,394,398,404,408,412,422,426,432,436,440,452,456,462,466,470,480,484,490,494,498,502,506,510,0,518,522,0,530,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 16, tag 7
theorem line16 : Paid .balanced 16 :=
  redeem .balanced 16 [2679,2671,2669,2848,2659,0,21,27,31,39,43,49,53,63,67,73,77,85,89,95,99,103,2790,394,398,404,408,412,422,426,432,436,440,452,456,462,466,470,480,484,490,494,498,502,506,510,0,518,522,0,530,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 17, tag 8
theorem line17 : Paid .balanced 17 :=
  redeem .balanced 17 [3377,3357,3355,3503,3341,0,15,19,3634,3640,725,729,733,737,741,745,749,3630,1060,1064,1070,1074,1078,1088,1092,1098,1102,1106,1110,1124,1128,1134,1138,1142,1152,1156,1162,1166,1170,1174,1178,1182,1186,1190,1194,1198,0,1206,1210,0,1218,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Relay.Grid.Short.line14
#print axioms Relay.Grid.Short.line15
#print axioms Relay.Grid.Short.line16
#print axioms Relay.Grid.Short.line17
end Relay.Grid.Short
