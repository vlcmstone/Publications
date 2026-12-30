import F50LiveHead
import F50Synchrony

/- After any cut at a live head the exact future increments, not
   just their parities, are independent of every attached field. -/
namespace Fixed50.TailLaw
open Bare Relay
open Contract (chain)
open Relay.Fibre (Live)
open Growth (leaves)
open Fixed50.Observable (state bits bitAt)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {a v : Tree} {i : Nat} {r : List Tree}

def jump (a : Tree) (i : Nat) := leaves (state a (i+1)) - leaves (state a i)
def stream (a : Tree) (i : Nat) : Nat → Nat := fun j => jump a (i+j)
def duplicate (a : Tree) (i : Nat) : Nat → Tree := fun j => Growth.third (state a (i+j))

theorem present (h : Live v) (j : Nat) : orbit v j = some (state v j) := by
  obtain ⟨b,e⟩ := h j
  exact e.trans (congrArg some (Observable.atTime e).symm)

theorem frame (h : Live v) (e : orbit a i = some (chain v r)) (j : Nat) :
    state a (i+j) = chain (state v j) r :=
  Observable.atTime (LiveHead.together h e (present h j)).1

theorem measure (h : Live v) (e : orbit a i = some (chain v r)) (j : Nat) :
    leaves (state a (i+j)) = leaves (state v j) + (r.map leaves).sum := by
  rw [frame h e j,Growth.rest]

theorem balance (h : Live v) (e : orbit a i = some (chain v r)) (j : Nat) :
    leaves (state a (i+j)) + leaves v = leaves (state a i) + leaves (state v j) := by
  rw [measure h e j,Observable.atTime e,Growth.rest]
  omega

theorem arguments (h : Live v) (e : orbit a i = some (chain v r)) :
    duplicate a i = duplicate v 0 := by
  funext j
  rw [duplicate,duplicate,Nat.zero_add,frame h e]
  exact LiveHead.third h (present h j) r

theorem step (h : Live v) (e : orbit a i = some (chain v r)) (j : Nat) :
    jump a (i+j) = jump v j := by
  unfold jump
  rw [Nat.add_assoc,measure h e (j+1),measure h e j]
  omega

theorem sequence (h : Live v) (e : orbit a i = some (chain v r)) :
    stream a i = jump v := funext (step h e)

theorem parity (h : Live v) (e : orbit a i = some (chain v r)) (j : Nat) :
    bitAt a (i+j) = bitAt v j :=
  congrArg Relay.Delta.bit (step h e j)

theorem splice (h : Live v) (e : orbit a i = some (chain v r)) (j : Nat) :
    bits a (i+j) = bits a i ++ bits v j := by
  have g : bitAt a ∘ (i + ·) = bitAt v := funext (parity h e)
  rewrite [bits,List.range_add,List.map_append,List.map_map,g]; rfl

theorem serialized (h : Live v) (e : orbit a i = some (chain v r)) (j : Nat) :
    SizeH.nodes (state a (i+j)) + SizeH.nodes v =
    SizeH.nodes (state a i) + SizeH.nodes (state v j) := by
  have m := balance h e j
  have b := Growth.nodes (state a (i+j))
  have c := Growth.nodes (state a i)
  have d := Growth.nodes v
  have f := Growth.nodes (state v j)
  omega

end

#print axioms Fixed50.TailLaw.present
#print axioms Fixed50.TailLaw.frame
#print axioms Fixed50.TailLaw.measure
#print axioms Fixed50.TailLaw.balance
#print axioms Fixed50.TailLaw.arguments
#print axioms Fixed50.TailLaw.step
#print axioms Fixed50.TailLaw.sequence
#print axioms Fixed50.TailLaw.parity
#print axioms Fixed50.TailLaw.splice
#print axioms Fixed50.TailLaw.serialized
end Fixed50.TailLaw
