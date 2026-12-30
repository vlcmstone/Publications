import F50Examples

/- These are the literal channels from the three reports, not a decoder
   built from their predicted running times. The theorem quantifies over
   the time. Agreement at the reported indices remains an experiment. -/
namespace Fixed50.Three
open Bare Relay Physical
open Fixed50.Examples (retired right tiny)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def emptyChannel : Word :=
  [true,true,true,true, true,true,true,true, false]

def idChannel : Word := emptyChannel ++ [true,false]

def rightChannel : Word :=
  [true,false,true,true, true,false,true,true, true,true,true,false,
   true,true,true,false, true,true,true,true, true,true,true,true,
   false,false,true,true]

theorem channels :
    channel (file 0 (Blocks.twin retired)) [] = emptyChannel ∧
    channel (file 0 (Blocks.twin retired)) [true,false] = idChannel ∧
    channel (file 0 (Blocks.twin right)) [false,true,true] = rightChannel := by
  refine ⟨?_,?_,?_⟩ <;> rfl'

#print axioms Fixed50.Three.channels
end Fixed50.Three
