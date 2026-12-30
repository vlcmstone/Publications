import F50Ten

namespace Fixed50.Parts
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Item20.rates : List Nat :=
  [3541,3525,3523,3698,3509,0,17,21,29,33,37,3835,3841,743,747,751,755,759,763,767,3831,1076,1080,1084,1092,1096,1100,1110,1114,1118,1126,1130,1134,1138,1152,1156,1160,1168,1172,1176,1186,1190,1194,1202,1206,1210,1214,1218,1222,0,1230,1234,0,1242,0]

theorem Item20.write : writeCheck 20 3758 := by
  with_unfolding_all exact ⟨rfl,rfl⟩

theorem Item20.ports : portsCheck 20 Item20.rates := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item20.low : ten (ask 20 Item20.rates) 0 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item20.second : ten (ask 20 Item20.rates) 10 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item20.third : ten (ask 20 Item20.rates) 20 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item20.fourth : ten (ask 20 Item20.rates) 30 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item20.high : ten (ask 20 Item20.rates) 40 := by
  with_unfolding_all exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro⟩

theorem Item20.paid : Fixed50.Grid.Paid 20 :=
  Parts.join 20 3758 Item20.rates Item20.write Item20.ports
    (Parts.assemble Item20.low Item20.second Item20.third Item20.fourth Item20.high)

#print axioms Fixed50.Parts.Item20.write
#print axioms Fixed50.Parts.Item20.ports
#print axioms Fixed50.Parts.Item20.low
#print axioms Fixed50.Parts.Item20.second
#print axioms Fixed50.Parts.Item20.third
#print axioms Fixed50.Parts.Item20.fourth
#print axioms Fixed50.Parts.Item20.high
#print axioms Fixed50.Parts.Item20.paid
end Fixed50.Parts
