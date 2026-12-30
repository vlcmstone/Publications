import RelayGrid

namespace Relay.Grid.Init
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

theorem checked : Layers.Questions .scan Header.headPart Header.toLane :=
  questions (m:=raw) (rates:=[0,11,15,19,23,27,31,35,39,43,47,51,55,59,63,538,540,405,409,413,417,421,425,429,433,437,441,445,449,453,457,461,465,469,473,477,481,485,489,493,497,0,505,509,0,517,0])
    ⟨(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),(by rfl'),True.intro⟩

theorem init (v : Blocks.Version) : Layers.Initial v := Bootstrap.init v checked

#print axioms Relay.Grid.Init.checked
#print axioms Relay.Grid.Init.init
end Relay.Grid.Init
