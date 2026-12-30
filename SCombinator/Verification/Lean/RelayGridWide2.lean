import RelayGrid

namespace Relay.Grid.Wide
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Physical position 6, tag 14
theorem line6 : Paid .relay 6 :=
  redeem .relay 6 [2968,2950,2948,3126,2934,0,17,21,29,33,37,3077,3073,579,583,587,595,599,603,613,617,621,629,633,637,649,653,657,665,669,673,683,687,691,699,703,707,711,715,719,723,727,731,735,739,743,0,751,755,0,763,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 7, tag 15
theorem line7 : Paid .relay 7 :=
  redeem .relay 7 [2605,2597,2593,2585,2581,0,17,23,27,35,39,45,49,2716,2712,723,727,731,739,743,747,757,761,765,773,777,781,785,789,793,797,801,805,809,813,817,821,825,829,833,837,841,845,849,853,857,0,865,869,0,877,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 8, tag 20
theorem line8 : Paid .relay 8 :=
  redeem .relay 8 [3240,3042,3040,3034,3042,0,19,25,29,33,43,47,53,57,61,3177,3173,713,717,721,729,733,737,741,753,757,761,769,773,777,781,785,789,793,797,801,805,809,813,817,821,825,829,833,837,841,0,849,853,0,861,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

-- Physical position 9, tag 21
theorem line9 : Paid .relay 9 :=
  redeem .relay 9 [3731,3531,3529,3525,3521,0,15,19,3656,3662,725,729,733,737,741,745,749,3652,1060,1064,1070,1074,1078,1088,1092,1098,1102,1106,1110,1124,1128,1134,1138,1142,1152,1156,1162,1166,1170,1174,1178,1182,1186,1190,1194,1198,0,1206,1210,0,1218,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Relay.Grid.Wide.line6
#print axioms Relay.Grid.Wide.line7
#print axioms Relay.Grid.Wide.line8
#print axioms Relay.Grid.Wide.line9
end Relay.Grid.Wide
