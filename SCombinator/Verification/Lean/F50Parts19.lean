import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item19.rates : List Nat :=
  [3479,3463,3461,3605,3447,0,17,21,29,33,37,3742,3748,743,747,751,755,759,763,767,3738,1076,1080,1084,1092,1096,1100,1110,1114,1118,1126,1130,1134,1138,1152,1156,1160,1168,1172,1176,1186,1190,1194,1202,1206,1210,1214,1218,1222,0,1230,1234,0,1242,0]

theorem Item19.write : writeCheck 19 3696 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item19.ports : portsCheck 19 Item19.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item19.low : ten (ask 19 Item19.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item19.second : ten (ask 19 Item19.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item19.third : ten (ask 19 Item19.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item19.fourth : ten (ask 19 Item19.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item19.high : ten (ask 19 Item19.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item19.paid : Fixed50.Grid.Paid 19 :=
  Parts.join 19 3696 Item19.rates Item19.write Item19.ports
    (Parts.assemble Item19.low Item19.second Item19.third Item19.fourth Item19.high)

#print axioms Fixed50.Parts.Item19.write
#print axioms Fixed50.Parts.Item19.ports
#print axioms Fixed50.Parts.Item19.low
#print axioms Fixed50.Parts.Item19.second
#print axioms Fixed50.Parts.Item19.third
#print axioms Fixed50.Parts.Item19.fourth
#print axioms Fixed50.Parts.Item19.high
#print axioms Fixed50.Parts.Item19.paid
end Fixed50.Parts
