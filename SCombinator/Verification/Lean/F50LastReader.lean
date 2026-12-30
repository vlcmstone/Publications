import F50LastClock

/- The last short probe sees one of two words. It is not a self-starting
   detector. The index of the small reader is not a grammar vertex. -/
namespace Fixed50.LastClock
open Bare Bare.Tree Relay Physical
open Relay.Engine (K Y slots)
open Relay.Taps.Model (short)
open Contract (chain)
open Growth (leaves)
open OutputGuard (J)
set_option maxHeartbeats 2600000
set_option maxRecDepth 12288


open Relay.Product (index small smallQ unit read)
open Relay.Witness (sample bits)

def word (p : Nat) : Word :=
  coefficients.map (fun a => !Delta.bit (value p a))

theorem residue (n : Nat) (a : Nat × Nat) :
    Delta.bit (value n a) = Delta.bit (value (n%2) a) := by
  have v : (a.2*n)%2=(a.2*(n%2))%2 := by
    rw [Nat.mul_mod a.2 n 2,Nat.mul_mod a.2 (n%2) 2,Nat.mod_mod]
  unfold value Delta.bit
  rw [Nat.add_mod a.1 (a.2*n) 2,Nat.add_mod a.1 (a.2*(n%2)) 2,v]

theorem parity {z : Tree} {d : List Tree} (h : spectrum z d) :
    bits d=word (leaves z%2) := by
  have b : bits d=(d.map leaves).map (fun n => !Delta.bit n) := by
    simp only [bits,Delta.odd,List.map_map,Function.comp_def]
  unfold spectrum at h
  rw [b,h,List.map_map]
  unfold word
  apply List.map_congr_left
  intro i _
  exact congrArg Bool.not (residue (leaves z) i)

theorem sample66 {z y : Tree} {r : List Tree} {w : Word} (h : Probe z r y w) :
    sample (chain (term z) r) 66=word (leaves z%2) := by
  obtain ⟨_,d,_,_,n,s,t,_⟩ := h
  have e := Witness.physical t 0
  rw [n,parity s,show sample y 0 = [] from rfl,List.append_nil] at e
  exact e

def state : Nat → Word → Nat
  | q,[] => q
  | q,b::w => state (unit small q b / 4) w

def timing (q p : Nat) :=
  state q ((word p).take 53) = (if p=0 then 97 else 103) ∧
  read small q (word p) = List.replicate 65 0 ++ [3] ∧
  state q (word p) = 104

def entrance (q : Nat) := q=68 ∨ q=69 ∨ q=74 ∨ q=75

theorem entry {q : Nat} (h : Language.Good 8 2 q) :
    entrance (index smallQ q) := by
  have j : q=73 ∨ q=70 ∨ q=67 ∨ q=83 := by
    simpa [Language.Good,Language.entries] using h
  rcases j with rfl|rfl|rfl|rfl <;> unfold entrance <;> decide

theorem timing68 : timing 68 0 ∧ timing 68 1 := by unfold timing; decide
theorem timing69 : timing 69 0 ∧ timing 69 1 := by unfold timing; decide
theorem timing74 : timing 74 0 ∧ timing 74 1 := by unfold timing; decide
theorem timing75 : timing 75 0 ∧ timing 75 1 := by unfold timing; decide

theorem readAt {q p : Nat} (h : entrance q) (e : p < 2) : timing q p := by
  have a : timing q 0 ∧ timing q 1 := by
    rcases h with rfl|rfl|rfl|rfl
    · exact timing68
    · exact timing69
    · exact timing74
    · exact timing75
  rcases (show p=0 ∨ p=1 by omega) with rfl|rfl
  · exact a.1
  · exact a.2

theorem cold {p : Nat} (e : p < 2) :
    read small 1 (word p)=List.replicate 66 0 ∧
      state 1 (word p)=(if p=0 then 38 else 37) := by
  rcases (show p=0 ∨ p=1 by omega) with rfl|rfl <;> decide

theorem contrast {z y : Tree} {r : List Tree} {w : Word} {q : Nat}
    (h : Probe z r y w) (g : Language.Good 8 2 q) :
    let b := sample (chain (term z) r) 66
    read small (index smallQ q) b = List.replicate 65 0 ++ [3] ∧
      state (index smallQ q) b = 104 ∧ read small 1 b = List.replicate 66 0 := by
  dsimp only
  rw [sample66 h]
  have e : leaves z%2 < 2 := Nat.mod_lt _ (by decide)
  have f := readAt (entry g) e
  exact ⟨f.2.1,f.2.2,(cold e).1⟩

#print axioms Fixed50.LastClock.residue
#print axioms Fixed50.LastClock.parity
#print axioms Fixed50.LastClock.sample66
#print axioms Fixed50.LastClock.entry
#print axioms Fixed50.LastClock.timing68
#print axioms Fixed50.LastClock.timing69
#print axioms Fixed50.LastClock.timing74
#print axioms Fixed50.LastClock.timing75
#print axioms Fixed50.LastClock.readAt
#print axioms Fixed50.LastClock.cold
#print axioms Fixed50.LastClock.contrast
end Fixed50.LastClock
