import F50Measure35

namespace Fixed50.Physical.Measure
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

theorem suffix34 : suffixDim 34 (177829,2845) :=
  inductiveStep (by decide) suffix35 (by decide +kernel)

theorem suffix33 : suffixDim 33 (192241,2855) :=
  inductiveStep (by decide) suffix34 (by decide +kernel)

theorem suffix32 : suffixDim 32 (207661,2865) :=
  inductiveStep (by decide) suffix33 (by decide +kernel)

theorem suffix31 : suffixDim 31 (224195,2875) :=
  inductiveStep (by decide) suffix32 (by decide +kernel)

theorem suffix30 : suffixDim 30 (239659,2885) :=
  inductiveStep (by decide) suffix31 (by decide +kernel)

#print axioms Fixed50.Physical.Measure.suffix34
#print axioms Fixed50.Physical.Measure.suffix33
#print axioms Fixed50.Physical.Measure.suffix32
#print axioms Fixed50.Physical.Measure.suffix31
#print axioms Fixed50.Physical.Measure.suffix30
end Fixed50.Physical.Measure
