import RelayGrid

namespace Relay.Grid.Short
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

-- Physical position 1, tag 51
theorem line1 : Paid .balanced 1 :=
  redeem .balanced 1 [3115,3089,3087,3083,3231,0,3224,3230,551,555,559,563,567,571,575,579,583,587,591,595,599,603,607,611,615,619,623,627,631,635,639,643,647,651,655,659,663,667,671,675,679,683,3220,772,776,782,0,794,798,0,808,0]
    ⟨⟨(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),True.intro⟩,
     ⟨(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),True.intro⟩⟩

#print axioms Relay.Grid.Short.line1
end Relay.Grid.Short
