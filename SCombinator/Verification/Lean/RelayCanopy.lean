import RelayFrontier
import RelayOtherWide
import RelayOtherShort
import RelayCertificate

/- Both lists of finite grid certificates are imported. The second writer
   is checked against the second action, independently in both versions. -/
namespace Relay.Canopy
open Rows Service Bare Bare.Tree Compile
open Growth (LargePath)
open Blocks (Version)
open _root_.Relay.Cycle (scan config image)
open ROM (little rename)
open Search (Bits)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u : Bits} {ids : List Nat} {x y : Tree}

theorem certified (v : Version) : Laws v := by
  refine ⟨Grid.Init.init v,Certificate.finite v,Root.writers v,?_⟩
  cases v
  · exact Alternate.relay
  · exact Alternate.balanced

theorem physical (v : Version) (p : Fin n) (M : ROM.Machine n) (u w : Bits) (q : Shape) :
    ∃ t, Free.Path (machine v (image p M u) w) t ∧ Cut v p M u w q t :=
  materialize (certified v) p M u w q

theorem extension {w a b} (e : Extends a b) (h : Cut v p M u w a x) :
    ∃ y, Free.Path x y ∧ Cut v p M u w b y := more (certified v) e h

#print axioms Relay.Canopy.certified
#print axioms Relay.Canopy.physical
#print axioms Relay.Canopy.extension
end Relay.Canopy
