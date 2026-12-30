import RelayGrid

namespace Relay.Grid.Short
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Physical position 6, tag 14
theorem line6 : Paid .balanced 6 :=
  redeem .balanced 6 [2970,2952,2950,3129,2936,0,17,21,29,33,37,3079,3075,579,583,587,595,599,603,613,617,621,629,633,637,649,653,657,665,669,673,683,687,691,699,703,707,711,715,719,723,727,731,735,739,743,0,751,755,0,763,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 7, tag 15
theorem line7 : Paid .balanced 7 :=
  redeem .balanced 7 [2605,2597,2593,2585,2581,0,17,23,27,35,39,45,49,2716,2712,723,727,731,739,743,747,757,761,765,773,777,781,785,789,793,797,801,805,809,813,817,821,825,829,833,837,841,845,849,853,857,0,865,869,0,877,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 8, tag 20
theorem line8 : Paid .balanced 8 :=
  redeem .balanced 8 [3150,2982,2980,2974,2982,0,19,25,29,33,43,47,53,57,61,3117,3113,713,717,721,729,733,737,741,753,757,761,769,773,777,781,785,789,793,797,801,805,809,813,817,821,825,829,833,837,841,0,849,853,0,861,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 9, tag 21
theorem line9 : Paid .balanced 9 :=
  redeem .balanced 9 [3734,3533,3531,3527,3523,0,15,19,3658,3664,725,729,733,737,741,745,749,3654,1060,1064,1070,1074,1078,1088,1092,1098,1102,1106,1110,1124,1128,1134,1138,1142,1152,1156,1162,1166,1170,1174,1178,1182,1186,1190,1194,1198,0,1206,1210,0,1218,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Relay.Grid.Short.line6
#print axioms Relay.Grid.Short.line7
#print axioms Relay.Grid.Short.line8
#print axioms Relay.Grid.Short.line9
end Relay.Grid.Short
