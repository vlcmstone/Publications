import F50Measure

namespace Fixed50.Physical.Measure
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

theorem suffix49 : suffixDim 49 (193,43) :=
  by unfold suffixDim; decide +kernel

theorem suffix48 : suffixDim 48 (13807,1760) :=
  inductiveStep (by decide) suffix49 (by decide +kernel)

theorem suffix47 : suffixDim 47 (13969,1770) :=
  inductiveStep (by decide) suffix48 (by decide +kernel)

theorem suffix46 : suffixDim 46 (27675,1780) :=
  inductiveStep (by decide) suffix47 (by decide +kernel)

theorem suffix45 : suffixDim 45 (36137,1790) :=
  inductiveStep (by decide) suffix46 (by decide +kernel)

#print axioms Fixed50.Physical.Measure.suffix49
#print axioms Fixed50.Physical.Measure.suffix48
#print axioms Fixed50.Physical.Measure.suffix47
#print axioms Fixed50.Physical.Measure.suffix46
#print axioms Fixed50.Physical.Measure.suffix45
end Fixed50.Physical.Measure
