import Std

/- Standalone conditional lemma. No infinite dispatch sequence is required.
   All fields describing the machine remain obligations for the application. -/
namespace FiniteCuts
abbrev Word := List Bool

structure Run where
  last : Nat
  time : Nat → Nat
  source : Nat → Word
  observed : Nat → Word
  start : observed (time 0) = source 0
  step : ∀ i, i < last → time i < time (i+1) ∧
    ∃ d : Word, d.length ≤ 1 ∧ source (i+1) = source i ++ d ∧
      observed (time (i+1)) = observed (time i) ++ d

theorem agree (r : Run) (n : Nat) (hn : n ≤ r.last) :
    r.observed (r.time n) = r.source n := by
  induction n with
  | zero => exact r.start
  | succ i ih =>
    obtain ⟨_, d, _, hs, ho⟩ := r.step i hn
    have e := ih (Nat.le_of_succ_le hn)
    exact ho.trans ((congrArg (fun w : Word => w ++ d) e).trans hs.symm)

theorem finalWord (r : Run) (stable : ∀ t, r.time r.last ≤ t →
    r.observed t = r.observed (r.time r.last)) (t : Nat)
    (ht : r.time r.last ≤ t) : r.observed t = r.source r.last :=
  (stable t ht).trans (agree r r.last (Nat.le_refl _))

theorem readers (r : Run) (a b : Nat → Option Word) (j : Nat)
    (order : r.time r.last ≤ j)
    (stable : ∀ t, r.time r.last ≤ t → r.observed t = r.observed (r.time r.last))
    (sync : ∀ t, a t = b t) (before : ∀ t, t < j → a t = none)
    (after : ∀ t, j ≤ t → a t = some (r.source r.last)) (t : Nat) :
    a t = b t ∧ (a t = none ∨ a t = some (r.observed t)) := by
  refine ⟨sync t, ?_⟩
  rcases Nat.lt_or_ge t j with h | h
  · exact Or.inl (before t h)
  · have e := finalWord r stable t (Nat.le_trans order h)
    exact Or.inr ((after t h).trans (congrArg some e.symm))
end FiniteCuts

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

namespace JointOutput

/-- All finite observations are covered by cuts, including when
    there are infinitely many silent dispatches. -/
theorem prefixSet (c : Cuts) (z : Word) :
    (∃ i, pre z (c.out i)) ↔ ∃ n, pre z (c.src n) := by
  constructor
  · rintro ⟨i,u,hu⟩
    obtain ⟨v,hv⟩ := sandwich c i
    exact ⟨i,u++v,by rw [hv,hu,List.append_assoc]⟩
  · rintro ⟨n,h⟩
    exact ⟨c.time n,by rw [atCut]; exact h⟩

theorem productive (c : Cuts) :
    (∀ m : Nat, ∃ i, m ≤ (c.out i).length) ↔
    (∀ m : Nat, ∃ n, m ≤ (c.src n).length) := by
  constructor
  · intro h0 m
    obtain ⟨i,h⟩ := h0 m
    obtain ⟨v,e⟩ := sandwich c i
    exact ⟨i,by rw [e,List.length_append]; omega⟩
  · intro h m
    obtain ⟨n,e⟩ := h m
    exact ⟨c.time n,by rw [atCut]; exact e⟩

/-- Agreement at cuts plus monotonicity allows no extra bit in the middle.
    In particular a silent step is silent throughout. -/
theorem between (c : Cuts) (i t : Nat)
    (lo : c.time i ≤ t) (hi : t ≤ c.time (i+1)) :
    c.out t = c.src i ∨ c.out t = c.src (i+1) := by
  obtain ⟨a,ha⟩ := c.mono _ _ lo
  obtain ⟨b,hb⟩ := c.mono _ _ hi
  obtain ⟨d,l,hs,_⟩ := c.segment i
  rw [atCut] at ha hb
  have e := congrArg List.length hb
  rw [hs,ha,List.length_append,List.length_append,List.length_append] at e
  by_cases z : a.length = 0
  · have az := List.length_eq_zero_iff.mp z
    left
    simpa [az] using ha
  · have bz : b = [] := List.length_eq_zero_iff.mp (by omega)
    right
    simpa [bz] using hb.symm
end JointOutput

#print axioms FiniteCuts.readers
#print axioms JointOutput.frame
#print axioms JointOutput.prefixSet
#print axioms JointOutput.productive
#print axioms JointOutput.between
