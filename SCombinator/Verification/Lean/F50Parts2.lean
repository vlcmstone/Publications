import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item2.rates : List Nat :=
  [3768,3593,3571,3565,3563,0,3722,3732,3718,1098,1102,1106,1114,1118,1122,1132,1136,1140,1148,1152,1156,1160,1164,1168,1172,1176,1180,1184,1188,1192,1196,1200,1204,1208,1212,1216,1220,1224,1228,1232,1236,1240,1244,1248,1252,1256,1260,1264,1268,0,1276,1280,0,1288,0]

theorem Item2.write : writeCheck 2 3888 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item2.ports : portsCheck 2 Item2.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item2.low : ten (ask 2 Item2.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item2.second : ten (ask 2 Item2.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item2.third : ten (ask 2 Item2.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item2.fourth : ten (ask 2 Item2.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item2.high : ten (ask 2 Item2.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item2.paid : Fixed50.Grid.Paid 2 :=
  Parts.join 2 3888 Item2.rates Item2.write Item2.ports
    (Parts.assemble Item2.low Item2.second Item2.third Item2.fourth Item2.high)

#print axioms Fixed50.Parts.Item2.write
#print axioms Fixed50.Parts.Item2.ports
#print axioms Fixed50.Parts.Item2.low
#print axioms Fixed50.Parts.Item2.second
#print axioms Fixed50.Parts.Item2.third
#print axioms Fixed50.Parts.Item2.fourth
#print axioms Fixed50.Parts.Item2.high
#print axioms Fixed50.Parts.Item2.paid
end Fixed50.Parts
