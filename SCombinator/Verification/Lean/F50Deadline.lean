import F50Due

/- Count only the prescribed local heads along one address. Free
   developments may already discharge one or several of these debts. -/
namespace Fixed50.Deadline
open Bare Bare.Tree Relay Free
open Contract (chain)
open Relay.Fibre (Live)
open Relay.Interleaved (Across)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {x y z a b : Tree} {i j k : Nat} {s r : List Nat}

inductive Route : Nat → Tree → Tree → Prop where
  | nil (x : Tree) : Route 0 x x
  | cons {p : Address} {x y z : Tree} {k : Nat} : Due p x y → Route k y z → Route (k+1) x z

theorem Route.cost (e : Route k x y) : Interleaved.Cost k x y := by
  induction e with
  | nil => exact Interleaved.unit _
  | cons h _ ih => rw [Nat.add_comm]; exact h.cost.follow ih

theorem Route.exact (e : Route k x y) : Cube.Cost k x y := by
  induction e with
  | nil => exact .nil _
  | cons h _ ih => exact .go h.outer.step ih

theorem Route.trans (e : Route i x y) (f : Route j y z) : Route (i+j) x z := by
  induction e with
  | nil => rw [Nat.zero_add];exact f
  | cons h _ ih => rw [Nat.succ_add];exact .cons h (ih f)

theorem Route.left (e : Route k x y) (h : Live x) (t : Tree) :
    Route k (app x t) (app y t) := by
  induction e with
  | nil => exact .nil _
  | cons d _ ih => exact .cons (.left h d) (ih (h.down d.cost.1))

theorem Route.right (e : Route k x y) (t : Tree) (h : Live t) :
    Route k (app t x) (app t y) := by
  induction e with
  | nil => exact .nil _
  | cons d _ ih => exact .cons (.right h d) ih

theorem Route.extra (e : Route k x y) (h : Live x) (r : List Tree) :
    Route k (chain x r) (chain y r) := by
  induction r generalizing x y with
  | nil => exact e
  | cons a r ih => exact ih (e.left h a) (h.ap a)

def Plan (x y : Tree) := ∃ k, Route k x y
theorem Plan.path (e : Plan x y) : Path x y := e.choose_spec.cost.1
theorem Plan.trans (e : Plan x y) (f : Plan y z) : Plan x z :=
  ⟨_,e.choose_spec.trans f.choose_spec⟩
theorem Plan.left (e : Plan x y) (h : Live x) (t : Tree) : Plan (app x t) (app y t) :=
  ⟨_,e.choose_spec.left h t⟩
theorem Plan.right (e : Plan x y) (t : Tree) (h : Live t) : Plan (app t x) (app t y) :=
  ⟨_,e.choose_spec.right t h⟩
theorem Plan.extra (e : Plan x y) (h : Live x) (r : List Tree) :
    Plan (chain x r) (chain y r) := ⟨_,e.choose_spec.extra h r⟩

theorem tour (h : Early.Tour s r x y) : Plan x y := by
  induction h with
  | nil => exact ⟨_,.nil _⟩
  | go h _ _ _ ih => exact ⟨_,.cons (.head h) ih.choose_spec⟩

/- Only continuously available protected heads are scheduled.
   No test on the source, detector or timestamp occurs here. -/
def LocalFair (f : Nat → Tree) :=
  (∀ i, Path (f i) (f (i+1))) ∧
  ∀ i p, (∀ j ≥ i, ∃ t, Due p (f j) t) →
    ∃ j ≥ i, ∃ t, Due p (f j) t ∧ Path t (f (j+1))

theorem weak {f} (h : WeakFair f) : LocalFair f := by
  refine ⟨fun i => .more (h.1 i) (.nil _),?_⟩
  intro i p waiting
  obtain ⟨j,d,a⟩ := h.2 i p (by
    intro j e
    obtain ⟨_,k⟩ := waiting j e
    exact ⟨_,k.outer⟩)
  obtain ⟨t,k⟩ := waiting j d
  exact ⟨j,d,t,k,by rw [k.outer.unique a]; exact .nil _⟩

theorem LocalFair.pays {f} (fair : LocalFair f) {p} (d : Due p x y) (h : Path x (f i)) :
    ∃ j ≥ i, Path y (f j) := by
  classical
  by_cases e : ∃ j ≥ i, Path y (f j)
  · exact e
  have u (j) (v : i≤j) : ∃ t, Due p (f j) t ∧ Path y t :=
    (d.project (h.trans (Beacon.span fair.1 v))).resolve_left (fun g => e ⟨j,v,g⟩)
  obtain ⟨j,v,t,g,b⟩ := fair.2 i p (by
    intro j v
    obtain ⟨_,k,_⟩ := u j v
    exact ⟨_,k⟩)
  obtain ⟨_,k,a⟩ := u j v
  rw [k.outer.unique g.outer] at a
  exact ⟨j+1,Nat.le.step v,a.trans b⟩

theorem Route.eventually {f} (e : Route k x y) (fair : LocalFair f) (h : Path x (f i)) :
    ∃ j ≥ i, Path y (f j) := by
  induction e generalizing i with
  | nil => exact ⟨_,le_rfl,h⟩
  | cons d _ ih =>
    obtain ⟨_,l,a⟩ := fair.pays d h
    obtain ⟨_,r,b⟩ := ih a
    exact ⟨_,Nat.le_trans l r,b⟩

theorem Route.budget (e : Route k x y) (h : Path x a) (d : k≤j) (g : Across j a b) :
    Path y b := (e.cost.wait d).2 _ (g.pre h)

#print axioms Fixed50.Deadline.Route.cost
#print axioms Fixed50.Deadline.Route.exact
#print axioms Fixed50.Deadline.Route.trans
#print axioms Fixed50.Deadline.Route.left
#print axioms Fixed50.Deadline.Route.right
#print axioms Fixed50.Deadline.Route.extra
#print axioms Fixed50.Deadline.tour
#print axioms Fixed50.Deadline.weak
#print axioms Fixed50.Deadline.LocalFair.pays
#print axioms Fixed50.Deadline.Route.eventually
#print axioms Fixed50.Deadline.Route.budget
end Fixed50.Deadline
