import F50Measure0

/- Replace the continuation by its measured pair, proved line by line.
   All closed tests here use the kernel. -/
namespace Fixed50.Physical
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

theorem lengths : front.length = 355 ∧ back.length = 20 := by
  constructor <;> rfl'
open Measure
theorem controlDim : dim controller = (649407,3185) := suffix0
theorem floorDim : dim Z = (650831,3250) := by
  rw [bottomDim,controlDim]
  decide +kernel
theorem flankDim : dim (outer Bare.Tree.S) = (664199,3191) := by
  rw [shellDim,controlDim]
  decide +kernel
theorem initialDim : dim (seed []) = (1315029,4317) := by
  rw [fold,List.foldr_nil,shellDim,controlDim,floorDim]
  decide +kernel
theorem baseHeight : height Z = 3250 := by
  have h := floorDim
  rw [correct] at h
  exact congrArg Prod.snd h
theorem sideHeight : height (outer Bare.Tree.S) = 3191 := by
  have h := flankDim
  rw [correct] at h
  exact congrArg Prod.snd h
theorem emptySize : SizeH.nodes (seed []) = 1315029 := by
  have h := initialDim
  rw [correct] at h
  exact congrArg Prod.fst h
theorem measures (w : Word) :
    SizeH.nodes (seed w) = 1315029 + 648*w.length ∧ height (seed w) = 4317 + 30*w.length :=
  affine w emptySize baseHeight sideHeight lengths.1
theorem framed (p z : Word) :
    SizeH.nodes (seed (channel p z)) = 1315677 + 1296*p.length + 648*z.length ∧
    height (seed (channel p z)) = 4347 + 60*p.length + 30*z.length := by
  obtain ⟨n,h⟩ := measures (channel p z)
  rw [lengthChannel] at n h
  constructor <;> omega
#print axioms Fixed50.Physical.controlDim
#print axioms Fixed50.Physical.floorDim
#print axioms Fixed50.Physical.flankDim
#print axioms Fixed50.Physical.initialDim
#print axioms Fixed50.Physical.lengths
#print axioms Fixed50.Physical.baseHeight
#print axioms Fixed50.Physical.sideHeight
#print axioms Fixed50.Physical.emptySize
#print axioms Fixed50.Physical.measures
#print axioms Fixed50.Physical.framed
end Fixed50.Physical
