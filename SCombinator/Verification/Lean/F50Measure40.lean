import F50Measure45

namespace Fixed50.Physical.Measure
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

theorem suffix44 : suffixDim 44 (36299,1800) :=
  inductiveStep (by decide) suffix45 (by decide +kernel)

theorem suffix43 : suffixDim 43 (49655,1839) :=
  inductiveStep (by decide) suffix44 (by decide +kernel)

theorem suffix42 : suffixDim 42 (63743,1983) :=
  inductiveStep (by decide) suffix43 (by decide +kernel)

theorem suffix41 : suffixDim 41 (72203,1993) :=
  inductiveStep (by decide) suffix42 (by decide +kernel)

theorem suffix40 : suffixDim 40 (83755,2003) :=
  inductiveStep (by decide) suffix41 (by decide +kernel)

#print axioms Fixed50.Physical.Measure.suffix44
#print axioms Fixed50.Physical.Measure.suffix43
#print axioms Fixed50.Physical.Measure.suffix42
#print axioms Fixed50.Physical.Measure.suffix41
#print axioms Fixed50.Physical.Measure.suffix40
end Fixed50.Physical.Measure
