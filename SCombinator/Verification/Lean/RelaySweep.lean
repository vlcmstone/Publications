import RelayStable

/- Develop every redex of the original tree, including nested ones.
   Newly created redexes are left for a later round. The resulting cuts
   are cofinal by the parallel triangle, independently of any compiler. -/
namespace Relay.Diamond
open Bare Bare.Tree Free
variable {a b c d : Tree}
def sweep : Tree → Tree
  | S => S
  | app (app (app S f) g) x => app (app (sweep f) (sweep x)) (app (sweep g) (sweep x))
  | app x y => app (sweep x) (sweep y)

theorem ordinary (k : ¬∃ f g, a=app (app S f) g) : sweep (app a b)=app (sweep a) (sweep b) := by
  rw [sweep.eq_def]
  split
  · contradiction
  · rename_i e
    cases e
    exact (k ⟨_,_,rfl⟩).elim
  · rename_i e
    cases e
    rfl

theorem triangle (p : Par a b) : Par b (sweep a) := by
  induction p with
  | leaf => exact .leaf
  | @node a b c d p q ih jh =>
    by_cases h : ∃ f g, a=app (app S f) g
    · obtain ⟨f,g,rfl⟩ := h
      obtain ⟨_,_,rfl,_,_⟩ := split2 p
      obtain ⟨_,_,e,u,v⟩ := split2 ih
      change app (app S (sweep f)) (sweep g) = _ at e
      cases e
      exact .fire u v jh
    · rw [ordinary h]
      exact .node ih jh
  | fire _ _ _ l r x => exact .node (.node l x) (.node r x)

theorem total (a : Tree) : Par a (sweep a) := triangle (refl a)
theorem monotone (h : Par a b) : Par (sweep a) (sweep b) := triangle (triangle h)
def stages (x : Tree) : Nat → Tree
  | 0 => x
  | k+1 => sweep (stages x k)
theorem every (h : Par a b) (k : Nat) : Par (stages a k) (stages b k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact monotone ih

theorem shift (x : Tree) (k : Nat) : stages (sweep x) k = stages x (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg sweep ih

theorem catchUp (g : Path a b) : ∃ k, Path b (stages a k) := by
  induction g with
  | nil => exact ⟨0,.nil _⟩
  | @more x y z e _ ih =>
    obtain ⟨k,g⟩ := ih
    exact ⟨k+1,by rw [← shift]; exact g.trans (serial (every (triangle (embed e)) k))⟩

theorem cofinal (x : Tree) : Views.Cofinal (stages x) :=
  ⟨fun _ => serial (total _),fun _ h => catchUp (a:=x) h⟩

theorem pays (h : Fibre.Live a) (k : Nat) : Beacon.Progress (stages a k) (stages a (k+1)) := by
  have g : Path a (stages a k) := Beacon.span (cofinal a).1 (Nat.zero_le k)
  obtain ⟨_,j⟩ := Projection.productive g h
  exact ⟨_,j,serial (triangle (embed (Free.headStep j)))⟩

#print axioms Relay.Diamond.triangle
#print axioms Relay.Diamond.monotone
#print axioms Relay.Diamond.catchUp
#print axioms Relay.Diamond.cofinal
#print axioms Relay.Diamond.pays
end Relay.Diamond
