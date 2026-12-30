import Schedules
namespace Contracts
variable {X L : Type} {R : X → X → Prop}
def Cofinal (R : X → X → Prop) (g : Nat → X) :=
  (∀ i, R (g i) (g (i+1))) ∧ ∀ u, R (g 0) u → ∃ i, R u (g i)
abbrev Word := List Bool
theorem finiteDepth (g : Nat → X) (c : Cofinal R g)
    (refl : ∀ x, R x x) (trans : ∀ {x y z}, R x y → R y z → R x z)
    (V W : X → Word → Option L) (target : Word → Option L)
    (extension : ∀ m : Nat, ∃ t, R (g 0) t ∧ ∀ y, R t y →
      ∀ w : Word, w.length ≤ m → V y w = target w ∧ W y w = target w) (m : Nat) :
    ∃ i, ∀ n ≥ i, ∀ w : Word, w.length ≤ m →
      V (g n) w = target w ∧ W (g n) w = target w := by
  obtain ⟨t,a,h⟩ := extension m
  obtain ⟨i,b⟩ := c.2 t a
  refine ⟨i,?_⟩
  intro n hn
  apply h
  induction hn with
  | refl => exact trans (refl t) b
  | step _ ih => exact trans ih (c.1 _)
theorem output (g : Nat → X) (c : Cofinal R g) (read : X → Option Word)
    (y : Word) (hit : ∃ t, R (g 0) t ∧ read t = some y)
    (persist : ∀ u v, R u v → read u = some y → read v = some y) :
    ∃ i, ∀ n ≥ i, read (g n) = some y :=
  Robust.tail c.1 c.2 (fun t => read t = some y) persist hit

theorem part {A : Type} (p : A → Bool) (xs : List A) :
    (xs.filter p).length + (xs.filter fun a => !(p a)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x l ih => cases h : p x <;> simp [h] <;> omega
theorem less {A : Type} (p q : A → Bool) (xs : List A) :
    (xs.filter fun x => p x && q x).length ≤ (xs.filter p).length := by
  induction xs with
  | nil => simp
  | cons x l ih => cases h : p x <;> cases j : q x <;> simp [h,j] <;> omega
-- Coverage of finite populations, allowing repeated summary codes.
theorem capacity {A B : Type} [DecidableEq B] (f : A → B) (xs : List A) (bs : List B)
    (cover : ∀ x ∈ xs, f x ∈ bs) (bound : Nat)
    (h : ∀ b ∈ bs, (xs.filter fun x => f x == b).length ≤ bound) :
    xs.length ≤ bs.length * bound := by
  induction bs generalizing xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons x l => have := cover x (by simp); simp at this
  | cons b bs ih =>
    let ys := xs.filter fun x => !(f x == b)
    have sub : ∀ x ∈ ys, f x ∈ bs := by
      intro x hx
      have ⟨m,n⟩ := List.mem_filter.mp hx
      rcases List.mem_cons.mp (cover x m) with e|e
      · simp [e] at n
      · exact e
    have d : ys.length ≤ bs.length * bound := by
      apply ih ys sub
      intro c hc
      unfold ys
      rw [List.filter_filter]
      apply Nat.le_trans _ (h c (by simp [hc]))
      exact less _ _ _
    have p := h b (by simp)
    have eq : (xs.filter fun x => f x == b).length + ys.length = xs.length := by
      unfold ys
      exact part (fun x => f x == b) xs
    rw [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega
#print axioms finiteDepth
#print axioms output
#print axioms capacity
end Contracts
