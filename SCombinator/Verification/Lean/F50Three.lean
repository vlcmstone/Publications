import F50ThreeSize
import F50RawTime

namespace Fixed50.Three
open Bare Relay Physical
open Fixed50.Examples (retired right tiny)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def Success (b y : Word) := ∃! j, RawTime.At (seed b) y j

theorem timed {n} (q : Fin n) (T : Tape.TM n) (z : Word) {y b : Word}
    (init : channel (file q (Blocks.twin T)) z=b)
    (h : LogProof.Result T (Contract.input q z) y) : Success b y := by
  subst b
  obtain ⟨j,g⟩ := (RawTime.source q (Blocks.twin T) z (w:=y)).mp h
  exact ⟨j,g,fun _ e => (RawTime.exclusive e g).1⟩

theorem matched :
    Success emptyChannel [] ∧ Success idChannel [false] ∧ Success rightChannel [true] :=
  ⟨timed 0 retired [] channels.1 tiny.1,
   timed 0 retired [true,false] channels.2.1 tiny.2.1,
   timed 0 right [false,true,true] channels.2.2 tiny.2.2⟩

#print axioms Fixed50.Three.timed
#print axioms Fixed50.Three.matched
end Fixed50.Three
