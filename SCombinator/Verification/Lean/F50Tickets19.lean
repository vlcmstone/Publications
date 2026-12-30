import F50Grid

namespace Fixed50.Grid
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Position 20, tag 8, side 0
theorem paid19 : Paid 19 :=
  redeem 19 3696 [3479,3463,3461,3605,3447,0,17,21,29,33,37,3742,3748,743,747,751,755,759,763,767,3738,1076,1080,1084,1092,1096,1100,1110,1114,1118,1126,1130,1134,1138,1152,1156,1160,1168,1172,1176,1186,1190,1194,1202,1206,1210,1214,1218,1222,0,1230,1234,0,1242,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Fixed50.Grid.paid19
end Fixed50.Grid
