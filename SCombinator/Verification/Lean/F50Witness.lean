import F50Examples
import F50Main
import F50Constants

namespace Fixed50.Examples
open Bare Relay Physical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def specimen (b c : Bool) := seed (channel record (raw b c))
def answers (b c : Bool) := LogProof.Result reread (Contract.input 0 (raw b c))

theorem common (b c : Bool) :
    JointGraph.Both (specimen b c) (answers b c) ∧ Numeric.sync (specimen b c) (answers b c) :=
  Main.together reread 0 (raw b c) (fun _ => Iff.rfl)
theorem equalSize (b c : Bool) :
    SizeH.nodes (specimen b c) = 1359093 ∧ height (specimen b c) = 6357 := by
  unfold specimen
  rw [(measures _).1,(measures _).2,width]
  decide

theorem returns (c : Bool) :
    let a := specimen true c
    ∃ j t, orbit a j=some t ∧ LeftmostH.iter a j=some t ∧ BareEvent.flat t ∧
      Beacon.On t ∧ Interfaces.stream t=[c] ∧ Numeric.timed a [c] j :=
  Parity.matched (common true c).1 (common true c).2 (endAtThree c).2

theorem silent :
    let a := specimen false false
    (∀ i, 3 ∉ Numeric.observe a i) ∧
    (∀ z, Free.Path a z → ¬Beacon.On z ∧ ¬BareEvent.flat z) ∧
    ∀ i, ∃ t u, orbit a i = some t ∧ LeftmostH.iter a i = some t ∧
      H t = some u ∧ LeftmostH.L t = some u ∧ Growth.leaves t < Growth.leaves u ∧ ¬Beacon.On t := by
  obtain ⟨b,k⟩ := common false false
  exact ⟨k.2.2.2 divergent,(JointGraph.silent b divergent).2,Total.growing b divergent⟩

#print axioms Fixed50.Examples.common
#print axioms Fixed50.Examples.equalSize
#print axioms Fixed50.Examples.returns
#print axioms Fixed50.Examples.silent
end Fixed50.Examples
