import F50ThreeSize

/- Channels, as printed in the external receipts. The equality is in
   this direction so an unexpected character cannot be read as a zero. -/
namespace Fixed50.Replay
open Bare Relay Physical Examples Three
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def printBits (x : Word) : String :=
  String.ofList (x.map (fun b => if b then '1' else '0'))

def negation (b : Bool) := channel (file 0 (Blocks.twin Examples.flip)) [false,b]
def readback (b c : Bool) := channel record (raw b c)

theorem prior :
    printBits emptyChannel = "111111110" ∧
    printBits idChannel = "11111111010" ∧
    printBits rightChannel = "1011101111101110111111110011" := by
  refine ⟨?_,?_,?_⟩ <;> rfl'

theorem flipBits (b : Bool) :
    printBits (negation b) = if b then
      "101110111011111011101110111111111011101011101110101110101010111010101011001"
    else
      "101110111011111011101110111111111011101011101110101110101010111010101011000" := by
  cases b <;> rfl'

theorem sameBits :
    printBits (readback true false) =
      "11111010101010111110101010101111101010111011111010101110111111110110" ∧
    printBits (readback true true) =
      "11111010101010111110101010101111101010111011111010101110111111110111" ∧
    printBits (readback false false) =
      "11111010101010111110101010101111101010111011111010101110111111110100" := by
  refine ⟨?_,?_,?_⟩ <;> rfl'

theorem sizes :
    (∀ b, Shape (negation b) 1363629 681815 6567) ∧
    (∀ b c, Shape (readback b c) 1359093 679547 6357) := by
  constructor
  · intro b
    cases b <;> exact shape (by rfl') rfl (by rfl')
  · intro b c
    exact shape (by unfold readback; rw [Examples.width]) rfl (by unfold readback; rw [Examples.width])

#print axioms Fixed50.Replay.prior
#print axioms Fixed50.Replay.flipBits
#print axioms Fixed50.Replay.sameBits
#print axioms Fixed50.Replay.sizes
end Fixed50.Replay
