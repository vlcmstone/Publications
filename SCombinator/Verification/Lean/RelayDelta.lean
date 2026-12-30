import GrowthLaw

/- From absolute parity to the parity of leaf increments. Index zero is the
   seed. The bit of the step out of state k is not used to report state k. -/
namespace Relay.Delta
open Bare Growth LeftmostH
def bit (n : Nat) : Bool := decide (n%2=1)
def flip (u b : Bool) : Bool := bif b then !u else u
def odd (t : Tree) := bit (leaves t)
def inc (u v : Tree) := bit (leaves v - leaves u)

theorem orientation (s : Tree) (P D c : Nat)
    (size : SizeH.nodes s + 288 = 1231065 + 1032*P + 912*D + 48*c) :
    odd s = true := by
  have h := Growth.nodes s
  have e : leaves s % 2 = 1 := by omega
  simp [odd,bit,e]
theorem monotone {u v : Tree} (h : Step u v) : leaves u ≤ leaves v := by
  induction h with
  | here f g x =>
    have p := positive x
    simp only [leaves]
    omega
  | left _ _ ih => simp only [leaves]; omega
  | right _ _ ih => simp only [leaves]; omega
theorem head {u v : Tree} (h : H u = some v) :
    leaves v - leaves u = leaves (third u) - 1 := by
  have e : leaves v + 1 = leaves u + leaves (third u) := (Growth.delta h []).2.2
  omega
theorem parity {m n : Nat} (h : m≤n) :
    flip (bit m) (bit (n-m)) = bit n := by
  have aux : ∀ a b : Nat, a%2=b%2 → bit a=bit b := by
    intro a b e
    simp only [bit,e]
  by_cases e : (n-m)%2=1
  · have j : bit (n-m)=true := by simp [bit,e]
    rw [j]
    by_cases q : m%2=1
    · have h' : n%2=0 := by omega
      simp [flip,bit,h',q]
    · have h' : n%2=1 := by omega
      simp [flip,bit,h',q]
  · have j : bit (n-m)=false := by simp [bit,e]
    rw [j]
    exact aux m n (by omega)
theorem next {u v : Tree} (h : Step u v) : flip (odd u) (inc u v) = odd v :=
  parity (monotone h)
theorem forH {u v : Tree} (h : H u = some v) : flip (odd u) (inc u v) = odd v :=
  next (Free.headStep h)
theorem forLO {u v : Tree} (h : L u = some v) : flip (odd u) (inc u v) = odd v :=
  next (LeftmostH.sound h)

inductive Letter where
  | data (b : Bool)
  | done
abbrev Log := List Letter
abbrev Machine (Q : Type) := Q → Bool → Q × Log
variable {Q : Type} (A : Machine Q)
def push (c : Q × Log) (b : Bool) : Q × Log :=
  let v := A c.1 b
  (v.1,c.2 ++ v.2)
def run (q : Q) (p : Nat → Bool) : Nat → Q × Log
  | 0 => (q,[])
  | k+1 => push A (run q p k) (p k)
def product : Machine (Q × Bool) := fun s b =>
  let r := flip s.2 b
  let v := A s.1 r
  ((v.1,r),v.2)
def start (q : Q) (first : Bool) := ((A q first).1,first)
def First (read : Nat → Log) (k : Nat) (w : List Bool) :=
  read k = w.map Letter.data ++ [.done] ∧ ∀ j, j<k → Letter.done ∉ read j

variable (q : Q) (first : Bool) (p b : Nat → Bool)
theorem prefixes (s : (A q first).2 = []) (o : p 0=first)
    (step : ∀ k, flip (p k) (b k) = p (k+1)) (k : Nat) :
    run (product A) (start A q first) b k =
      (((run A q p (k+1)).1,p k),(run A q p (k+1)).2) := by
  induction k with
  | zero => simp [run,push,start,o,s]
  | succ k ih =>
    rw [run,ih]
    conv => rhs; rw [run]
    simp only [push,product,step]

theorem same (s : (A q first).2 = []) (o : p 0=first)
    (step : ∀ k, flip (p k) (b k) = p (k+1)) :
    (fun k => (run (product A) (start A q first) b k).2) =
    (fun k => (run A q p (k+1)).2) := by
  funext k
  rw [prefixes A q first p b s o step]

theorem timing (s : (A q first).2 = []) (o : p 0=first)
    (step : ∀ k, flip (p k) (b k) = p (k+1)) (k : Nat) (w : List Bool) :
    First (fun j => (run (product A) (start A q first) b j).2) k w ↔
    First (fun j => (run A q p (j+1)).2) k w := by
  rw [same A q first p b s o step]

theorem trajectory (s : (A q first).2 = []) (t : Nat → Tree) (o : odd (t 0) = first)
    (h : ∀ j, Step (t j) (t (j+1))) :
    (fun k => (run (product A) (start A q first) (fun j => inc (t j) (t (j+1))) k).2) =
    (fun k => (run A q (fun j => odd (t j)) (k+1)).2) :=
  same A q first _ _ s o (fun j => next (h j))

#print axioms Relay.Delta.orientation
#print axioms Relay.Delta.head
#print axioms Relay.Delta.forH
#print axioms Relay.Delta.forLO
#print axioms Relay.Delta.prefixes
#print axioms Relay.Delta.same
#print axioms Relay.Delta.timing
#print axioms Relay.Delta.trajectory
end Relay.Delta
