import Std

/- Standalone proof interface. Not part of the seven historical roots.
   The fields of Cuts are assumptions to discharge, not machine facts. -/
namespace JointOutput
abbrev Word := List Bool
def pre (u v : Word) : Prop := ∃ w, v = u ++ w

def block (b : Bool) : Word :=
  [false,true,true,b] ++ List.replicate 9 false
def header : Word := [true,true,false,true] ++ List.replicate 9 false
def literal (w : Word) : Word := header ++ block true ++ w.flatMap block
def pair (w : Word) : Word := w.flatMap (fun b => [true,b])

def drain : Word → Word
  | true :: b :: xs => b :: drain xs
  | _ => []

theorem stop (w rest : Word) : drain (pair w ++ false :: rest) = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change b :: drain (pair w ++ false :: rest) = b :: w
    exact congrArg (List.cons b) ih

def place : Word → Word → Word
  | [], tail => tail
  | b :: bs, tail => place bs (block b ++ tail)

theorem placed (log tail : Word) :
    place log tail = log.reverse.flatMap block ++ tail := by
  induction log generalizing tail with
  | nil => simp [place]
  | cons b bs ih =>
    rw [place, ih]
    simp [List.reverse_cons, List.flatMap_append, List.append_assoc]

theorem frame (w rest : Word) :
    drain (pair (header ++ block true ++ place w.reverse []) ++ false :: rest)
      = literal w := by
  rw [stop, placed]
  simp [literal]

structure Cuts where
  time : Nat → Nat
  src : Nat → Word
  out : Nat → Word
  inc : ∀ i, time i < time (i+1)
  mono : ∀ i j, i ≤ j → pre (out i) (out j)
  init : out (time 0) = src 0
  segment : ∀ i, ∃ d : Word, d.length ≤ 1 ∧
    src (i+1) = src i ++ d ∧ out (time (i+1)) = out (time i) ++ d

theorem atCut (c : Cuts) (n : Nat) : c.out (c.time n) = c.src n := by
  induction n with
  | zero => exact c.init
  | succ n ih =>
    obtain ⟨d, _, hs, ho⟩ := c.segment n
    exact ho.trans ((congrArg (fun w => w ++ d) ih).trans hs.symm)

theorem cofinal (c : Cuts) (n : Nat) : n ≤ c.time n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.lt_of_le_of_lt ih (c.inc n)

theorem sandwich (c : Cuts) (n : Nat) : pre (c.out n) (c.src n) := by
  rw [← atCut c n]
  exact c.mono _ _ (cofinal c n)

theorem common (p : Nat → Word) (r d : Nat → Option Word)
    (j : Nat) (w : Word) (sync : ∀ i, r i = d i)
    (before : ∀ i, i < j → r i = none)
    (after : ∀ i, j ≤ i → r i = some w)
    (doneOut : ∀ i, j ≤ i → p i = w) (i : Nat) :
    r i = d i ∧ (r i = none ∨ r i = some (p i)) := by
  refine ⟨sync i, ?_⟩
  rcases Nat.lt_or_ge i j with h | h
  · exact Or.inl (before i h)
  · exact Or.inr ((after i h).trans (congrArg some (doneOut i h).symm))
end JointOutput
