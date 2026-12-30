import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item11.rates : List Nat :=
  [3832,3635,3633,3629,3629,0,17,21,29,33,37,3766,3772,743,747,751,755,759,763,767,3762,1076,1080,1084,1092,1096,1100,1110,1114,1118,1126,1130,1134,1138,1152,1156,1160,1168,1172,1176,1186,1190,1194,1202,1206,1210,1214,1218,1222,0,1230,1234,0,1242,0]

theorem Item11.write : writeCheck 11 3888 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item11.ports : portsCheck 11 Item11.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item11.low : ten (ask 11 Item11.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item11.second : ten (ask 11 Item11.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item11.third : ten (ask 11 Item11.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item11.fourth : ten (ask 11 Item11.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item11.high : ten (ask 11 Item11.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item11.paid : Fixed50.Grid.Paid 11 :=
  Parts.join 11 3888 Item11.rates Item11.write Item11.ports
    (Parts.assemble Item11.low Item11.second Item11.third Item11.fourth Item11.high)

#print axioms Fixed50.Parts.Item11.write
#print axioms Fixed50.Parts.Item11.ports
#print axioms Fixed50.Parts.Item11.low
#print axioms Fixed50.Parts.Item11.second
#print axioms Fixed50.Parts.Item11.third
#print axioms Fixed50.Parts.Item11.fourth
#print axioms Fixed50.Parts.Item11.high
#print axioms Fixed50.Parts.Item11.paid
end Fixed50.Parts
