import Restore46
namespace Return47
open Head45 Head45.Term
def plug (a : Term) (xs : List Term) := xs.foldl Term.ap a
def tree (st : Term × List Term) := plug st.1 st.2
theorem treeSp (a : Term) (l : List Term) : tree (spine a l) = plug a l := by
  induction a generalizing l with
  | S | atom => rfl
  | ap f x ih _ => exact ih (x::l)

inductive Steps : Term → Term → Prop where
  | refl (a) : Steps a a
  | step (f g x : Term) (l : List Term) {b} :
      Steps (plug (f ⬝ x ⬝ (g ⬝ x)) l) b → Steps (plug (S ⬝ f ⬝ g ⬝ x) l) b

theorem sound {n st z} (h : run n st = some z) : Steps (tree st) (tree z) := by
  induction n generalizing st with
  | zero => simp [run] at h; subst st; exact .refl _
  | succ n ih =>
    rcases st with ⟨h1,l⟩
    cases h1 with
    | atom | ap => simp [run] at h
    | S =>
      match l with
      | [] | [_] | [_,_] => simp [run] at h
      | f::g::x::xs =>
        have k := ih (st:=spine f (x::ap g x::xs)) h
        rw [treeSp] at k
        exact .step f g x xs k

theorem Steps.extend {u v} (h : Steps u v) (xs : List Term) :
    Steps (plug u xs) (plug v xs) := by
  induction h with
  | refl => exact .refl _
  | step f g x l _ ih =>
    simp only [plug, ← List.foldl_append] at ih ⊢
    exact .step f g x (l ++ xs) ih

theorem nativeNested (c : Prog) (a p b y : Term) (m : Nat) :
    ∃ z ys, Via z y ∧ ∀ xs, Steps
      (plug (call (code b c) a p b m ⬝ t y) xs)
      (plug ((if eval c m then p else a) ⬝ t z) (ys ++ xs)) := by
  obtain ⟨z,⟨_,h⟩,v⟩ := nested c a p b y m
  obtain ⟨ys,r⟩ := h []
  have k := sound r
  rw [treeSp,treeSp] at k
  refine ⟨z,ys,v,fun xs => ?_⟩
  simpa [plug,List.foldl_append] using k.extend xs

def Last (A B : Nat → Nat) (i j : Nat) :=
  j ≤ i ∧ A i < B j ∧ ∀ k, k ≤ i → A i < B k → k ≤ j

theorem lastRank (A B : Nat → Nat) (hb : ∀ i j, i ≤ j → B i ≤ B j) (i j : Nat) :
    Last A B i j ↔ j = i ∧ A i < B i := by
  constructor
  · rintro ⟨le,lt,mx⟩
    have vi := Nat.lt_of_lt_of_le lt (hb j i le)
    exact ⟨Nat.le_antisymm le (mx i (Nat.le_refl _) vi),vi⟩
  · rintro ⟨rfl,h⟩
    exact ⟨Nat.le_refl _,h,fun _ l _ => l⟩
theorem letterCheck {α : Type} (A B : Nat → Nat) (hb : ∀ i j, i ≤ j → B i ≤ B j)
    (u v : Nat → α) (n : Nat) :
    (∀ i, i < n → ∃ j, Last A B i j ∧ u i = v j) ↔
    (∀ i, i < n → A i < B i ∧ u i = v i) := by
  simp only [lastRank A B hb, and_assoc, exists_eq_left]
#print axioms nativeNested
#print axioms letterCheck
end Return47
