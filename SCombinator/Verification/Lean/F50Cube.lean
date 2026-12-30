import RelayShelter

/- A3. Geometry of a prepared family, counted in single free contractions
   of occurrences. Paths in the lower bound may leave the chosen vertices.
   No observation, atomicity or law of union is presupposed. -/
namespace Fixed50.Cube
open Bare Bare.Tree Free Relay
open LeftmostH (Step ar)
open Relay.Fibre (Live)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {x y z u v t : Tree} {i j k : Nat}
inductive Cost : Nat → Tree → Tree → Prop where
  | nil (x : Tree) : Cost 0 x x
  | go {i : Nat} {x y z : Tree} : Step x y → Cost i y z → Cost (i+1) x z

theorem Cost.forget (p : Cost i x y) : Path x y := by
  induction p with
  | nil => exact .nil _
  | go e _ ih => exact .more e ih
theorem count (p : Path x y) : ∃ i, Cost i x y := by
  induction p with
  | nil => exact ⟨_,.nil _⟩
  | more e _ ih =>
    obtain ⟨_,k⟩ := ih
    exact ⟨_,.go e k⟩
theorem Cost.pos (p : Cost i x y) (k : ¬Path y x) : 1 ≤ i := by
  cases p with
  | nil => exact (k (.nil _)).elim
  | go => omega
theorem Cost.trans (p : Cost i x y) (q : Cost j y z) : Cost (i+j) x z := by
  induction p with
  | nil => rw [Nat.zero_add]; exact q
  | go e _ ih => rw [Nat.succ_add]; exact .go e (ih q)
theorem Cost.left (p : Cost i x y) (t : Tree) : Cost i (app x t) (app y t) := by
  induction p with
  | nil => exact .nil _
  | go e _ ih => exact .go (.left _ e) ih
theorem Cost.right (p : Cost i x y) (t : Tree) : Cost i (app t x) (app t y) := by
  induction p with
  | nil => exact .nil _
  | go e _ ih => exact .go (.right _ e) ih
theorem Cost.combine (p : Cost i x y) (q : Cost j u v) : Cost (i+j) (app x u) (app y v) :=
  (p.left u).trans (q.right y)

theorem splitCost (h : Live x) (p : Cost k (app x y) z) :
    ∃ i j u v, i+j=k ∧ z=app u v ∧ Cost i x u ∧ Cost j y v := by
  generalize e : app x y=t at p
  induction p generalizing x y with
  | nil => exact ⟨0,0,x,y,rfl,e.symm,.nil _,.nil _⟩
  | go f _ ih =>
    subst_vars
    cases f with
    | here =>
      have d := h.wide
      simp [ar] at d
    | left _ d =>
      obtain ⟨i,j,u,v,w,l,r,s⟩ := ih (h.down (.more d (.nil _))) rfl
      exact ⟨i+1,j,u,v,by omega,l,.go d r,s⟩
    | right _ d =>
      obtain ⟨i,j,u,v,w,l,r,s⟩ := ih h rfl
      exact ⟨i,j+1,u,v,by omega,l,r,.go d s⟩

abbrev Mask := Nat → Bool
def idle : Mask := fun _ => false
def Incl (d : List Nat) (a b : Mask) := ∀ j ∈ d, a j=true → b j=true
def gap (d : List Nat) (a b : Mask) := (d.filter (fun j => !(a j) && b j)).length
theorem inclBoth {d e : List Nat} {a b : Mask} :
    Incl (d++e) a b ↔ Incl d a b ∧ Incl e a b := by
  constructor
  · intro h
    exact ⟨fun _ j => h _ (List.mem_append.mpr (.inl j)),
      fun _ j => h _ (List.mem_append.mpr (.inr j))⟩
  · rintro ⟨l,r⟩ j k
    exact (List.mem_append.mp k).elim (l j) (r j)
theorem gapBoth (d e : List Nat) (a b : Mask) : gap (d++e) a b = gap d a b + gap e a b := by
  simp [gap,List.filter_append]

/-- At each reserved occurrence there is a last contraction and
    a local proof that it cannot be undone. Wait allows arbitrary
    preliminary work. Live forbids a contraction across the join. -/
inductive Layout : List Nat → Tree → (Mask → Tree) → Prop where
  | still (x : Tree) : Layout [] x (fun _ => x)
  | last (j : Nat) {x y : Tree} : Step x y → (¬Path y x) →
      Layout [j] x (fun a => if a j then y else x)
  | wait {x y : Tree} {d : List Nat} {f : Mask → Tree} :
      Path x y → Layout d y f → Layout d x f
  | join {d e : List Nat} {x y : Tree} {f g : Mask → Tree} :
      Live x → Layout d x f → Layout e y g →
      Layout (d++e) (app x y) (fun a => app (f a) (g a))

variable {d e : List Nat} {f g : Mask → Tree} {a b : Mask}
theorem Layout.access (l : Layout d x f) (a : Mask) : Path x (f a) := by
  induction l with
  | still => exact .nil _
  | last j h _ =>
    dsimp only
    split
    · exact .more h (.nil _)
    · exact .nil _
  | wait p _ ih => exact p.trans ih
  | join _ _ _ l r => exact l.pair r

theorem Layout.upper (l : Layout d x f) (h : Incl d a b) : Cost (gap d a b) (f a) (f b) := by
  induction l with
  | still => exact .nil _
  | last j p _ =>
    have w := h j (by simp)
    cases s : a j <;> cases t : b j
    · simp [gap,s,t];exact .nil _
    · simp [gap,s,t];exact .go p (.nil _)
    · have r := w s; rw [t] at r; contradiction
    · simp [gap,s,t];exact .nil _
  | wait _ _ ih => exact ih h
  | join _ _ _ ih jh =>
    rw [gapBoth]
    exact (ih (inclBoth.mp h).1).combine (jh (inclBoth.mp h).2)

theorem Layout.lower (l : Layout d x f) (p : Cost k (f a) (f b)) :
    Incl d a b ∧ gap d a b ≤ k := by
  induction l generalizing k with
  | still => simp [Incl,gap]
  | last j _ irrevers =>
    cases s : a j <;> cases t : b j
    · simp [Incl,gap,s,t]
    · have q := p
      simp only [s,t,Bool.false_eq_true,ite_false,ite_true] at q
      have u := q.pos irrevers
      simp [Incl,gap,s,t,u]
    · simp only [s,t,Bool.false_eq_true,ite_false,ite_true] at p
      exact (irrevers p.forget).elim
    · simp [Incl,gap,s,t]
  | wait _ _ ih => exact ih p
  | join h l _ ih jh =>
    obtain ⟨i,j,u,v,w,r,pl,pr⟩ := splitCost (h.down (l.access a)) p
    cases r
    obtain ⟨l₁,l₂⟩ := ih pl
    obtain ⟨r₁,r₂⟩ := jh pr
    rw [gapBoth,inclBoth]
    exact ⟨⟨l₁,r₁⟩,by omega⟩

theorem Layout.order (l : Layout d x f) : Path (f a) (f b) ↔ Incl d a b := by
  constructor
  · intro p
    obtain ⟨_,c⟩ := count p
    exact (l.lower c).1
  · intro h
    exact (l.upper h).forget

theorem Layout.ext (l : Layout d x f) (h : ∀ i ∈ d, a i=b i) : f a=f b := by
  induction l with
  | still => rfl
  | last j =>
    dsimp only
    rw [h j (by simp)]
  | wait _ _ ih => exact ih h
  | join _ _ _ ih jh =>
    exact congrArg₂ app (ih fun _ g => h _ (List.mem_append.mpr (.inl g)))
      (jh fun _ g => h _ (List.mem_append.mpr (.inr g)))

theorem Layout.reflect (l : Layout d x f) (h : f a=f b) (i : Nat) (q : i ∈ d) : a i=b i := by
  have r : Incl d a b := l.order.mp (by rw [h];exact .nil _)
  have s : Incl d b a := l.order.mp (by rw [h];exact .nil _)
  have j := r i q
  have k := s i q
  cases u : a i with
  | false =>
    cases v : b i with
    | false => rfl
    | true => have c := k v; rw [u] at c; contradiction
  | true => exact (j u).symm

theorem cube_distance (l : Layout d x f) (h : Incl d a b) :
    Cost (gap d a b) (f a) (f b) ∧ ∀ k, Cost k (f a) (f b) → gap d a b ≤ k :=
  ⟨l.upper h,fun _ p => (l.lower p).2⟩

#print axioms Fixed50.Cube.Cost.combine
#print axioms Fixed50.Cube.splitCost
#print axioms Fixed50.Cube.Layout.access
#print axioms Fixed50.Cube.Layout.order
#print axioms Fixed50.Cube.Layout.ext
#print axioms Fixed50.Cube.Layout.reflect
#print axioms Fixed50.Cube.cube_distance
end Fixed50.Cube
