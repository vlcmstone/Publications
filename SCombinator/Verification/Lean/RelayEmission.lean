import RelayJourney

namespace Relay.Emission
open Bare Growth Contract Compile Journey Ordinary Pace
open Blocks (Version twin trailer)
open Rows (embed)
open Schedule (digit)
open Witness (sample bits)
open Envelope (Walk)
open Bank (Reads Writes)
set_option maxHeartbeats 2600000
set_option maxRecDepth 12288

def input (v : Version) (r w : List Bool) :=
  Input.load (data v r w) (Orientation.bottom (controller v))
def scrap (p r : Tree) : List Tree :=
  Start.waste p r ++ [BinaryShell.residue p r,Boot.pad r]

theorem entry (v : Version) (r w : List Bool) :
    Opening.finish (controller v) (input v r w) =
      chain (start v r w) (scrap (controller v) (input v r w)) := rfl
theorem terminal (v : Version) (y : Tree) (r : List Tree) :
    BareEvent.flat (chain (body v [] y) r) := by
  apply (BareEvent.sizeSignal _).mpr
  unfold LogProof.Dup
  rw [argsChain,List.append_nil]
  exact ⟨.S,.S,OutputGuard.F::OutputGuard.F::Beacon.flag::Engine.t y::r,rfl⟩

theorem payAppend (a b : List Nat) : pay (a++b) = pay a ++ pay b :=
  List.filter_append _ _
theorem soundPrefix {p : List Nat} {w : List Bool} (k : 3 ∈ p) (e : p = w.map digit) :
    False := by
  rw [e] at k
  obtain ⟨j,_,h⟩ := List.mem_map.mp k
  cases j <;> contradiction
theorem member {o : List Nat} (h : 3 ∈ o) : 3 ∈ pay o :=
  List.mem_filter.mpr ⟨h,by decide⟩

variable {v : Version} {r w : List Bool} {n : Nat}
def Covered (x : Tree) (j : Nat) (o : List Nat) :=
  Walk 0 0 (sample x j) o ∧ o.length=j
def Halt (x : Tree) (w : List Bool) :=
  ∃ (j : Nat) (y : Tree) (o : List Nat), orbit x j = some y ∧ BareEvent.flat y ∧
    (o++[3]).length=j ∧ pay o=w.map digit ∧
    ∀ k, Walk 0 0 (sample x (j+k)) (o++[3]++(sample y k).map (fun _ => 0))

theorem release {y : Tree} {o : List Bool}
    (b : Span 7 7 (start v r w) (body v [] y) 0 3 (o.map digit ++ [3]) 1) :
    Halt (machine v r w) o := by
  let p := controller v
  let z := input v r w
  obtain ⟨d,l,os,g,u,_,h,f,k⟩ := b (scrap p z)
  have tr : Trace (Opening.finish (controller v) (input v r w)) d (chain (body v [] y) l) := by
    rw [entry v r w]
    exact g
  obtain ⟨pre,rfl⟩ := k rfl
  have full := Arcs.concat (Opening.trace p z) tr rfl
  have m : (Opening.dups p z ++ d).length = 13+d.length := by rw [List.length_append]; rfl
  have atTime := full.run.1
  rw [m] at atTime
  refine ⟨13+d.length,_,List.replicate 13 0 ++ pre,atTime,terminal _ _ _,?_,?_,?_⟩
  · rw [List.append_assoc,List.length_append,u,List.length_replicate]
  · rw [payAppend,empty,List.nil_append]
    rw [payAppend] at f
    exact List.append_cancel_right (show pay pre ++ [3] = _ from f)
  · intro j
    rw [Nat.add_assoc,List.append_assoc _ pre [3],List.append_assoc]
    apply Envelope.transport (controller v) (input v r w)
    rw [Witness.physical tr]
    exact h (.done _ _)

theorem running {s : Decision.St} (b : Run v (start v r w) (embed s) n) :
    ∃ j o, n ≤ j ∧ Covered (machine v r w) j o ∧ 3 ∉ o := by
  let p := controller v
  let z := input v r w
  obtain ⟨y,c,a,_,_,span,eq⟩ := b
  obtain ⟨d,l,os,g,u,f,h,m,_⟩ := span (scrap p z)
  rw [← entry v r w] at g
  have tr := g
  refine ⟨13+d.length,List.replicate 13 0 ++ os,by omega,⟨?_,?_⟩,?_⟩
  · apply Envelope.transport (controller v) (input v r w)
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

#print axioms Relay.Emission.entry
#print axioms Relay.Emission.terminal
#print axioms Relay.Emission.release
#print axioms Relay.Emission.running
end Relay.Emission
