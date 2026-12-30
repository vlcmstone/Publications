import RelayAlternate

namespace Relay.Alternate
set_option maxHeartbeats 2800000
set_option maxRecDepth 12288

-- Physical position 17, tag 8, writer 1. Each equality uses the actual high branch.
theorem balanced : Valid .balanced :=
  redeem .balanced 3668 [3439,3419,3417,3596,3403,0,15,19,3727,3733,725,729,733,737,741,745,749,3723,1060,1064,1070,1074,1078,1088,1092,1098,1102,1106,1110,1124,1128,1134,1138,1142,1152,1156,1162,1166,1170,1174,1178,1182,1186,1190,1194,1198,0,1206,1210,0,1218,0]
    (by constructor <;> rfl')
    (by with_unfolding_all exact ⟨⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
     ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Relay.Alternate.balanced
end Relay.Alternate
