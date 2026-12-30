import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item5.rates : List Nat :=
  [3767,3601,3599,3605,3583,0,17,21,29,33,37,3742,3748,743,747,751,755,759,763,767,3738,1076,1080,1084,1092,1096,1100,1110,1114,1118,1126,1130,1134,1138,1152,1156,1160,1168,1172,1176,1186,1190,1194,1202,1206,1210,1214,1218,1222,0,1230,1234,0,1242,0]

theorem Item5.write : writeCheck 5 3858 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item5.ports : portsCheck 5 Item5.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item5.low : ten (ask 5 Item5.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item5.second : ten (ask 5 Item5.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item5.third : ten (ask 5 Item5.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item5.fourth : ten (ask 5 Item5.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item5.high : ten (ask 5 Item5.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item5.paid : Fixed50.Grid.Paid 5 :=
  Parts.join 5 3858 Item5.rates Item5.write Item5.ports
    (Parts.assemble Item5.low Item5.second Item5.third Item5.fourth Item5.high)

#print axioms Fixed50.Parts.Item5.write
#print axioms Fixed50.Parts.Item5.ports
#print axioms Fixed50.Parts.Item5.low
#print axioms Fixed50.Parts.Item5.second
#print axioms Fixed50.Parts.Item5.third
#print axioms Fixed50.Parts.Item5.fourth
#print axioms Fixed50.Parts.Item5.high
#print axioms Fixed50.Parts.Item5.paid
end Fixed50.Parts
