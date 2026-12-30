import F50Frontier
import RelayNumeric

namespace Fixed50.Coverage
open Bare Relay Growth Contract Physical Temporal Pace
open Relay.Schedule (digit)
open Relay.Witness (sample bits)
open Relay.Envelope (Walk)
open Relay.Emission (scrap Halt Covered payAppend soundPrefix member)
open Frontier (Run beginAt)
set_option maxHeartbeats 2600000
set_option maxRecDepth 12288

def input (r w : Word) := Safety.body (channel r w)
theorem entry (r w : List Bool) :
    Opening.finish controller (input r w) =
      chain (beginAt r w) (scrap controller (input r w)) := rfl
theorem terminal (y : Tree) (r : List Tree) :
    BareEvent.flat (chain (body [] y) r) := by
  apply (BareEvent.sizeSignal _).mpr
  unfold LogProof.Dup
  rw [argsChain,List.append_nil]
  exact ⟨.S,.S,OutputGuard.F::OutputGuard.F::Beacon.flag::Engine.t y::r,rfl⟩

variable {r w : Word} {n : Nat}
theorem release {y : Tree} {o : List Bool}
    (b : Span 7 7 (beginAt r w) (body [] y) 0 3 (o.map digit ++ [3]) 1) :
    Halt (seed (channel r w)) o := by
  let p := controller
  let z := input r w
  obtain ⟨d,l,os,g,u,_,h,f,k⟩ := b (scrap p z)
  have tr : Trace (Opening.finish controller (input r w)) d (chain (body [] y) l) := by
    rw [entry r w]
    exact g
  obtain ⟨pre,rfl⟩ := k rfl
  have full := Arcs.concat (Opening.trace p z) tr rfl
  have m : (Opening.dups p z ++ d).length = 13+d.length := by rw [List.length_append]; rfl
  have atTime := full.run.1
  rw [m] at atTime
  refine ⟨13+d.length,_,List.replicate 13 0 ++ pre,atTime,terminal _ _,?_,?_,?_⟩
  · rw [List.append_assoc,List.length_append,u,List.length_replicate]
  · rw [payAppend,empty,List.nil_append]
    rw [payAppend] at f
    exact List.append_cancel_right (show pay pre ++ [3] = _ from f)
  · intro j
    rw [Nat.add_assoc,List.append_assoc _ pre [3],List.append_assoc]
    apply Envelope.transport controller (input r w)
    rw [Witness.physical tr]
    exact h (.done _ _)

theorem running {s : Decision.St} (b : Run (beginAt r w) (.run (Rows.embed s)) n) :
    ∃ j o, n ≤ j ∧ Covered (seed (channel r w)) j o ∧ 3 ∉ o := by
  let p := controller
  let z := input r w
  obtain ⟨y,c,a,_,_,span,eq⟩ := b
  obtain ⟨d,l,os,g,u,f,h,m,_⟩ := span (scrap p z)
  rw [← entry r w] at g
  have tr := g
  refine ⟨13+d.length,List.replicate 13 0 ++ os,by omega,⟨?_,?_⟩,?_⟩
  · apply Envelope.transport controller (input r w)
    have e := Witness.physical tr 0
    rw [Nat.add_zero,sample,List.append_nil] at e
    rw [e]
    have w : Walk 7 0 (bits d ++ []) (os++[]) := h (.nil _ _)
    simpa only [List.append_nil] using w
  · rw [List.length_append,List.length_replicate,u]
  · intro g
    have q := member g
    rw [payAppend,empty,List.nil_append,m] at q
    exact soundPrefix (List.mem_append.mpr (Or.inl q)) eq

theorem onColumn (p : Simulation.Laws) {n : Nat}
    (M : ROM.Machine n) (a : Fin n) (z : Word) {R : Word → Prop}
    (e : ∀ w, LogProof.Result (M false) (Contract.input a z) w ↔ R w) :
    Numeric.sync (atInput a M z) R := by
  have k := Frontier.entry p a M z
  apply Numeric.compileSync
  · intro w d
    have g := (Cycle.graph a M [] z w).mp ((e w).mpr d)
    obtain ⟨y,h⟩ := Frontier.finish p k g
    exact release h
  · intro d i
    have ng : ¬ ∃ w, LogProof.Result (M false) (Contract.input a z) w :=
      fun ⟨w,b⟩ => d ⟨w,(e w).mp b⟩
    obtain ⟨u,h,_⟩ := Cycle.productive a M [] z ng i
    have r := Frontier.live p k h
    rw [Nat.zero_add] at r
    exact running r

theorem tape (p : Simulation.Laws) {n : Nat}
    (T : Tape.TM n) (a : Fin n) (z : Word) {R : Word → Prop}
    (e : ∀ w, LogProof.Result T (Contract.input a z) w ↔ R w) :
    Numeric.sync (atInput a (Blocks.twin T) z) R :=
  onColumn p (Blocks.twin T) a z e

#print axioms Fixed50.Coverage.entry
#print axioms Fixed50.Coverage.terminal
#print axioms Fixed50.Coverage.release
#print axioms Fixed50.Coverage.running
#print axioms Fixed50.Coverage.onColumn
#print axioms Fixed50.Coverage.tape
end Fixed50.Coverage
