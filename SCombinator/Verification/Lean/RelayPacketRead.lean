import RelayScene

/- Decode by the swapped destination and reject malformed noncanonical
   messages by re-encoding. No table lookup or machine simulation. -/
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

def bits (r : List Nat) := (r.dropLast.map (fun k => decide (k=48))).reverse
def edit (i : Nat) := (decide (i=39 ∨ i=40),decide (i=38 ∨ i=40))
def decode (p : Fin n) : List Nat → Option (Fin n × Bool × Bool)
  | [] => none
  | i::r =>
    let z := Search.val (bits r)
    if h : z<n then
      let q := ROM.rename p ⟨z,h⟩
      let m := edit i
      if Canopy.packet p q m.1 m.2=i::r then some (q,m) else none
    else none

theorem digits (l : Bits) : bits (l.map Events.digit ++ [50]) = l.reverse := by
  have f : (fun b => decide (Events.digit b=48)) = id := by funext b; cases b <;> rfl
  simp [bits,List.map_map,Function.comp_def,f]
theorem modes (w d : Bool) : edit (Events.edit w d) = (w,d) := by
  cases w <;> cases d <;> rfl

theorem recover (p q : Fin n) (w d : Bool) :
    decode p (Canopy.packet p q w d) = some (q,w,d) := by
  unfold Canopy.packet Events.code
  simp only [decode,digits,List.reverse_reverse,ROM.value,dite_eq_left (ROM.rename p q).isLt,
    modes]
  simp [Canopy.packet,Events.code,ROM.swap]

theorem only {q : Fin n} {w d : Bool} (k : decode p ids=some (q,w,d)) :
    ids=Canopy.packet p q w d := by
  cases ids with
  | nil => contradiction
  | cons i l =>
    simp only [decode] at k
    split at k
    · split at k
      · rename_i h
        cases k
        exact h.symm
      · contradiction
    · contradiction

theorem aligned {q : Shape} (g : Placed v p M u q c ids x) (h : 8∉ids) :
    3≤ar x ∧ (scan x).1=ids := by
  induction q generalizing c ids x with
  | leaf =>
    obtain ⟨a,e⟩ := openNode g h
    exact ⟨a,congrArg Prod.fst e⟩
  | fork l r hl _ =>
    rw [Placed] at g
    obtain ⟨a,b,t,rfl,k,_,f,_⟩ := g
    have d : 3≤ar a := by
      unfold Edge at f
      split at f
      · exact (halt f).1
      · exact (hl f (packet _ _ _ _)).1
    refine ⟨?_,congrArg Prod.fst (fork k h)⟩
    unfold duo
    rw [LeftmostH.width,ar]
    omega

theorem heads {i : Bool} {q : Shape} (g : Edge v p M (Placed v p M u q) c i x) : 3≤ar x := by
  unfold Edge at g
  split at g
  · exact (halt g).1
  · exact (aligned g (packet _ _ _ _)).1

#print axioms Relay.Look.digits
#print axioms Relay.Look.modes
#print axioms Relay.Look.recover
#print axioms Relay.Look.only
#print axioms Relay.Look.aligned
#print axioms Relay.Look.heads
end Relay.Look
