import F50ReplayWords
import F50Three
import F50Witness
import F50Lawful

/- No time prediction or cutoff occurs in these assertions. For every
   successful witness the index is unique, and after that index both
   channels keep the whole raw output, including any final zero. -/
namespace Fixed50.Replay
open Bare Relay Physical Examples Three
set_option maxHeartbeats 2600000
set_option maxRecDepth 12288

def Growing (a : Tree) : Prop :=
  (∀ i, 3 ∉ Numeric.observe a i) ∧
  (∀ z, Free.Path a z → ¬Beacon.On z ∧ ¬BareEvent.flat z) ∧
  ∀ i, ∃ t u, orbit a i = some t ∧ LeftmostH.iter a i = some t ∧
    H t = some u ∧ LeftmostH.L t = some u ∧ Growth.leaves t < Growth.leaves u ∧ ¬Beacon.On t

def Graph : Prop :=
  Success emptyChannel [] ∧ Success idChannel [false] ∧ Success rightChannel [true] ∧
  (∀ b, Success (negation b) [!b]) ∧ (∀ c, Success (readback true c) [c]) ∧
  Growing (seed (readback false false))

theorem signal (law : Simulation.Laws) {n : Nat} (T : Tape.TM n) (q : Fin n)
    (z : Word) {y b : Word} (init : channel (file q (Blocks.twin T)) z=b)
    (h : LogProof.Result T (Contract.input q z) y) : Success b y := by
  subst b
  let R := LogProof.Result T (Contract.input q z)
  obtain ⟨p,s⟩ := Main.togetherVia law T q z (R:=R) (fun _ => Iff.rfl)
  obtain ⟨j,g⟩ := RawTime.signal p s (show R y from h)
  exact ⟨j,g,fun _ e => (RawTime.exclusive e g).1⟩

theorem noSignal (law : Simulation.Laws) {n : Nat} (T : Tape.TM n) (q : Fin n)
    (z : Word) (h : ¬∃ w, LogProof.Result T (Contract.input q z) w) :
    Growing (seed (channel (file q (Blocks.twin T)) z)) := by
  let R := LogProof.Result T (Contract.input q z)
  obtain ⟨b,k⟩ := Main.togetherVia law T q z (R:=R) (fun _ => Iff.rfl)
  exact ⟨k.2.2.2 h,(JointGraph.silent b h).2,Total.growing b h⟩

theorem witnesses (law : Simulation.Laws) : Graph :=
  ⟨signal law retired 0 [] channels.1 tiny.1,
   signal law retired 0 [true,false] channels.2.1 tiny.2.1,
   signal law Examples.right 0 [false,true,true] channels.2.2 tiny.2.2,
   fun b => signal law Examples.flip 0 [false,b] rfl (negate b),
   fun c => signal law reread 0 (raw true c) rfl (endAtThree c).2,
   noSignal law reread 0 (raw false false) divergent⟩

#print axioms Fixed50.Replay.signal
#print axioms Fixed50.Replay.noSignal
#print axioms Fixed50.Replay.witnesses
end Fixed50.Replay
