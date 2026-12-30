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
