import F50Measure25

namespace Fixed50.Physical.Measure
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

theorem suffix24 : suffixDim 24 (321229,2945) :=
  inductiveStep (by decide) suffix25 (by decide +kernel)

theorem suffix23 : suffixDim 23 (334573,2955) :=
  inductiveStep (by decide) suffix24 (by decide +kernel)

theorem suffix22 : suffixDim 22 (349105,2965) :=
  inductiveStep (by decide) suffix23 (by decide +kernel)

theorem suffix21 : suffixDim 21 (362077,2975) :=
  inductiveStep (by decide) suffix22 (by decide +kernel)

theorem suffix20 : suffixDim 20 (391163,2985) :=
  inductiveStep (by decide) suffix21 (by decide +kernel)

#print axioms Fixed50.Physical.Measure.suffix24
#print axioms Fixed50.Physical.Measure.suffix23
#print axioms Fixed50.Physical.Measure.suffix22
#print axioms Fixed50.Physical.Measure.suffix21
#print axioms Fixed50.Physical.Measure.suffix20
end Fixed50.Physical.Measure
