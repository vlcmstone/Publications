import Std
namespace Cursor
abbrev Word := List Bool
abbrev Log := List Word
def data (x : Word) (l : Log) := x ++ l.reverse.flatten
def queue (x : Word) (l : Log) := (data x l).drop l.length
def write (a : Nat → Word) (i : Nat) (b : Bool) := if b then a i else []
def tick (a : Nat → Word) : Nat × Word → Nat × Word
 | (i,[]) => (i,[])
 | (i,b::r) => (i+1,r ++ write a i b)
def push (a : Nat → Word) (x : Word) (l : Log) : Log :=
  match (queue x l).head? with
  | none => l
  | some b => write a l.length b :: l
def decode (x : Word) (l : Log) := (l.length,queue x l)
theorem address (x : Word) (l : Log) :
    (queue x l).head? = (data x l)[l.length]? := by
  simp [queue,List.head?_drop]
theorem halt (x : Word) (l : Log) (h : l.length ≤ (data x l).length) :
    queue x l = [] ↔ (data x l).length = l.length := by
  simp [queue]; omega
theorem grow (x : Word) (l : Log) (w : Word) :
    data x (w::l) = data x l ++ w := by simp [data,List.append_assoc]
theorem exactStep (a : Nat → Word) (x : Word) (l : Log) :
    decode x (push a x l) = tick a (decode x l) ∧
    (l.length ≤ (data x l).length →
      (push a x l).length ≤ (data x (push a x l)).length) := by
  cases h : queue x l with
  | nil => simp [push,h,decode,tick]
  | cons b r =>
    have e : l.length < (data x l).length := by
      have g := congrArg List.length h
      simp only [queue,List.length_drop,List.length_cons] at g
      omega
    have d : (data x l).drop (l.length+1) = r := by
      change (data x l).drop l.length = b::r at h
      rw [← List.drop_drop,h];rfl
    simp only [push,h,List.head?_cons,decode,tick,List.length_cons,grow,List.length_append]
    constructor
    · simp only [queue,grow,List.length_cons,List.drop_append_of_le_length e,d]
    · omega
def run {α : Type} (f : α → α) : Nat → α → α
 | 0,q => q
 | n+1,q => f (run f n q)
theorem allSteps (a : Nat → Word) (x : Word) (n : Nat) :
    let l := run (push a x) n []
    decode x l = run (tick a) n (0,x) ∧ l.length ≤ (data x l).length := by
  induction n with
  | zero => simp [run,decode,queue,data]
  | succ n ih =>
    obtain ⟨eq,h⟩ := ih
    obtain ⟨f,g⟩ := exactStep a x (run (push a x) n [])
    exact ⟨f.trans (congrArg (tick a) eq),g h⟩
#print axioms allSteps
end Cursor
