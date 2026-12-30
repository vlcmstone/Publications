import F50Grid

namespace Fixed50.Grid
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Position 2, tag 66, side 0
theorem paid1 : Paid 1 :=
  redeem 1 3826 [3675,3531,3509,3503,3501,0,3660,3670,3656,1098,1102,1106,1114,1118,1122,1132,1136,1140,1148,1152,1156,1160,1164,1168,1172,1176,1180,1184,1188,1192,1196,1200,1204,1208,1212,1216,1220,1224,1228,1232,1236,1240,1244,1248,1252,1256,1260,1264,1268,0,1276,1280,0,1288,0]
    (by with_unfolding_all exact ⟨⟨rfl,rfl⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩⟩)

#print axioms Fixed50.Grid.paid1
end Fixed50.Grid
