import RelaySight
import RelayExtract

/- Recover the whole header from the seed descendant itself. -/
namespace Relay.Look
open Bare Bare.Tree Service Canopy
open Contract (chain)
open Markers (note Detached)
open Blocks (Version)
open Search (Bits)
open LeftmostH (ar)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u : Bits} {ids : List Nat} {x y a b : Tree} {r : List Tree}

def read (v : Version) (n : Nat) (x : Tree) (s : Bits) : Option (Label n) :=
  match Extract.read v n x with
  | none => none
  | some (j,w) =>
    if h : j<n then
      let p : Fin n := ⟨j,h⟩
      walk p s (Contract.input p w) x
    else none


theorem whole {q : Shape} {w : Bits} (g : Scene v p M (Blocks.trailer p) w q x)
    (f : Free.Path (Compile.machine v (Cycle.image p M (Blocks.trailer p)) w) x) (s : Bits) :
    read v n x s=answer M s q (Contract.input p w) := by
  have b := Extract.physical v p M w x f
  unfold read
  rw [b]
  simp only [dite_eq_left p.isLt]
  obtain ⟨y,rfl,k⟩ := g
  have d := correct k (by simp) s
  cases s with
  | nil => rfl
  | cons i t => rw [walk,unwrap]; rw [walk] at d; exact d


#print axioms Relay.Look.whole
end Relay.Look
