import RelayRoute

namespace Relay.Connection
open Bare Bare.Tree Engine Drive Stacks Rows Compile _root_.Relay.Ledger Bank
open Blocks (Version)
open Growth (LargePath)
open Contract (chain)
open _root_.Relay.Route (carrier trial)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {v : Version} {u : State} {i : Row} {z : Tree}
  {l : List Tree} {a rest : List Row}

theorem bypass (r : Reads v) (w : Writes v) (d : rows = a ++ i::rest)
    (mem : Memory v u z) (log : Beacon.Notes l u.out) (f : enabled i u = false) :
    ∃ k z' l', Memory v u z' ∧ Beacon.Notes l' u.out ∧
      LargePath 2 k (Start.cursor v (i::rest) z l) (Start.cursor v rest z' l') := by
  obtain ⟨words,h,g⟩ := mem
  obtain ⟨n,l',x,y,_,bx,stack,note,path⟩ := trial r w d h g log
  unfold carrier at path
  rw [f] at path note
  have b := g.size
  have q := prog v rest
  have byCarrier := stack.size
  have reset := (move25 bx (bySnap q b) byCarrier).thenDo (move35 b byCarrier q)
  obtain ⟨out,c,j⟩ := reset.applyTo note
  exact ⟨_,bridge z y,out,Bank.renew ⟨words,h,g⟩ byCarrier,c,Drive.comp path j⟩

theorem commit (r : Reads v) (w : Writes v) (d : rows = a ++ i::rest)
    (mem : Memory v u z) (log : Beacon.Notes l u.out) (f : enabled i u = true)
    {e es} (edge : i.edges = e::es) (ok : allowed e u = true) :
    ∃ k z' l', 0 < k ∧ Memory v (update i e u) z' ∧ Beacon.Notes l' (update i e u).out ∧
      LargePath 2 k (Start.cursor v (i::rest) z l) (Start.cursor v rows z' l') := by
  obtain ⟨words,h,g⟩ := mem
  obtain ⟨n,l',x,y,positive,bx,stack,note,path⟩ := trial r w d h g log
  unfold carrier at path
  rw [f] at path note
  have start := move28 bx (bySnap (prog v rest) g.size) stack.size (prog v rows)
  obtain ⟨out,c,j⟩ := start.applyTo note
  have pos : i ∈ rows := by rw [d]; simp
  exact ⟨n+16,y,out,by omega,⟨_,.write h pos f edge ok,stack⟩,c,Drive.comp path j⟩

def lines (r : Reads v) (w : Writes v) : Local.Lines v where
  bank := Memory v
  init := Bank.init v
  miss := fun d m l e => bypass r w d m l e
  hit := fun d m l e j a => commit r w d m l e j a

def witness (r : Reads v) (w : Writes v) {n : Nat} (T : Tape.TM n) (q : Fin n)
    (x : List Bool) :
    Refine.Realization (Blocks.core v (layout v n T q) x) (Blocks.init T q x) :=
  Local.realization (lines r w) (rom T q) x

theorem simulates (r : Reads v) (w : Writes v) :
    Transfer.SimulatesWith v (layout v) :=
  Transfer.transfer (v:=v) (c:=layout v) (fun _ T q x => ⟨witness r w T q x⟩)
theorem relay (r : Reads .relay) (w : Writes .relay) :
    Standard.Simulates (layout .relay) := simulates r w
theorem balanced (r : Reads .balanced) (w : Writes .balanced) :
    Transfer.SimulatesWith .balanced (layout .balanced) := simulates r w
theorem equivalence (r : Reads v) (w : Writes v) (f : Standard.Words →. Standard.Words) :
    Partrec f ↔ Transfer.implements v (layout v) f :=
  Transfer.equivalence (simulates r w) f

theorem sameSeed (r : Reads v) (w : Writes v) {n} (T : Tape.TM n) (q : Fin n)
    (x y : List Bool) :
    let a := machine v (rom T q) x
    let R := LogProof.Result T (Contract.input q x)
    (R y ↔ Beacon.Answer orbit a y) ∧ (R y ↔ Beacon.Answer LeftmostH.iter a y) ∧
    (R y ↔ ∃ z, Free.Path a z ∧ Beacon.On z ∧ Interfaces.stream z=y) ∧
    (∀ z t, Free.Path a z → Beacon.On z → Free.Path z t →
      Beacon.On t ∧ Interfaces.stream t=Interfaces.stream z ∧ R (Interfaces.stream z)) := by
  dsimp only
  rw [← exactSeed v n T q x]
  exact BinaryLift.functional (Transfer.seeded (simulates r w) n T q x) y

#print axioms Relay.Connection.bypass
#print axioms Relay.Connection.commit
#print axioms Relay.Connection.lines
#print axioms Relay.Connection.witness
#print axioms Relay.Connection.simulates
#print axioms Relay.Connection.relay
#print axioms Relay.Connection.balanced
#print axioms Relay.Connection.equivalence
#print axioms Relay.Connection.sameSeed
end Relay.Connection
