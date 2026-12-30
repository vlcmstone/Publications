import RelayPlan
import RelayMaximal

/- Uniform budgets for arbitrarily interleaved outermost waves. Each
   counted wave must really take every outermost redex. The free paths
   before, after and between them can have arbitrary finite lengths. -/
namespace Relay.Interleaved
open Fibre (Live)
open Beacon (rounds outer outerPath)
open Bare Bare.Tree Free LeftmostH
open Contract (chain)
open Growth (LargePath)
open Blocks (Version)
open Search (Bits)
open Canopy (Shape Node Done Outcome)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {a b d x y z t : Tree} {k m : Nat} {s r : List Tree}
  {n : Nat} {p : Fin n} {v : Version} {M : ROM.Machine n} {u w : Bits} {c : Tape.Cfg n}
  {ids : List Nat} {i : Bool} {l q : Shape}


open InnerAudit (Through Maximal)

inductive Across : Nat → Tree → Tree → Prop where
  | free {x y : Tree} : Path x y → Across 0 x y
  | more {k : Nat} {x a y : Tree} : Path x a → Across k (outer a) y → Across (k+1) x y

theorem maximal : Maximal outer := by
  refine ⟨rfl,?_⟩
  intro a b
  rw [outer]
  split
  · exact .inl (by assumption)
  · exact .inr ⟨rfl,fun _ _ => by assumption⟩

theorem Across.extend (h : Across k x y) (g : Through m t x) : Through (m+k) t y := by
  induction h generalizing m with
  | free e =>
    rw [Nat.add_zero]
    cases g with
    | initial f => exact .initial (f.trans e)
    | add f a b => exact .add f a (b.trans e)
  | @more k x a y e b ih =>
    have u : Through m t a := by
      cases g with
      | initial f => exact .initial (f.trans e)
      | add f a b => exact .add f a (b.trans e)
    rw [Nat.add_succ,← Nat.succ_add]
    exact ih (.add u (maximal.wave _) (.nil _))

theorem Across.through (h : Across k x y) : Through k x y := by
  simpa only [Nat.zero_add] using h.extend (Through.initial (.nil x))

theorem Across.path (h : Across k x y) : Path x y := h.through.path

theorem Across.cut (h : Across (k+m) x y) : ∃ t, Across k x t ∧ Across m t y := by
  induction k generalizing x with
  | zero =>
    rw [Nat.zero_add] at h
    exact ⟨x,.free (.nil _),h⟩
  | succ k ih =>
    rw [Nat.succ_add] at h
    cases h with
    | more f t =>
      obtain ⟨_,i,j⟩ := ih t
      exact ⟨_,.more f i,j⟩

theorem Across.pre (h : Across k x y) (g : Path a x) : Across k a y := by
  cases h with
  | free e => exact .free (g.trans e)
  | more e s => exact .more (g.trans e) s

theorem Across.apart (h : Across k (app x a) y) (l : Live x) :
    ∃ b d, y=app b d ∧ Across k x b ∧ Across k a d := by
  induction k generalizing x a with
  | zero =>
    obtain ⟨_,_,rfl,i,j⟩ := Fibre.apart l h.path
    exact ⟨_,_,rfl,.free i,.free j⟩
  | succ k ih =>
    cases h with
    | more e t =>
      obtain ⟨_,_,rfl,i,j⟩ := Fibre.apart l e
      rw [Schedule.appOuter (l.down i)] at t
      obtain ⟨_,_,rfl,d,f⟩ := ih t (l.down (i.trans (outerPath _)))
      exact ⟨_,_,rfl,.more i d,.more j f⟩

def Cost (k : Nat) (x y : Tree) := Path x y ∧ ∀ t, Across k x t → Path y t

theorem Cost.wait (g : Cost k x y) (l : k≤m) : Cost m x y := by
  refine ⟨g.1,?_⟩
  intro t h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨_,u,f⟩ := h.cut
  exact (g.2 _ u).trans f.path

theorem Cost.follow (g : Cost k x y) (h : Cost m y z) : Cost (k+m) x z := by
  refine ⟨g.1.trans h.1,?_⟩
  intro t d
  obtain ⟨_,u,f⟩ := d.cut
  exact h.2 _ (f.pre (g.2 _ u))

theorem Cost.fork (g : Cost k x y) (h : Cost m a b) (l : Live x) :
    Cost (max k m) (app x a) (app y b) := by
  refine ⟨g.1.pair h.1,?_⟩
  intro t p
  obtain ⟨_,_,rfl,i,j⟩ := p.apart l
  exact ((g.wait (Nat.le_max_left _ _)).2 _ i).pair ((h.wait (Nat.le_max_right _ _)).2 _ j)

theorem unit (x : Tree) : Cost 0 x x := ⟨.nil _,fun _ p => p.path⟩
theorem head (h : H x=some y) : Cost 1 x y := by
  refine ⟨.more (Free.headStep h) (.nil _),?_⟩
  intro t f
  cases f with
  | more i j => exact ((Schedule.head h).2 _ i).trans j.path

theorem fast (g : LargePath 2 k x y) : Cost k x y := by
  induction g with
  | nil => exact unit _
  | go e _ _ ih => rw [Nat.add_comm]; exact (head e).follow ih

def Plan (x y : Tree) := ∃ k, Cost k x y
theorem Plan.path (g : Plan x y) : Path x y := g.choose_spec.1
theorem Plan.trans (g : Plan x y) (h : Plan y z) : Plan x z :=
  ⟨_,g.choose_spec.follow h.choose_spec⟩
theorem Plan.pair (g : Plan x y) (h : Plan a b) (l : Live x) : Plan (app x a) (app y b) :=
  ⟨_,g.choose_spec.fork h.choose_spec l⟩
theorem Plan.extra (g : Plan x y) (l : Live x) (s : List Tree) :
    Plan (chain x s) (chain y s) := by
  induction s generalizing x y with
  | nil => exact g
  | cons a r ih => exact ih (g.pair ⟨_,unit a⟩ l) (l.ap a)

#print axioms Relay.Interleaved.maximal
#print axioms Relay.Interleaved.Across.through
#print axioms Relay.Interleaved.Across.apart
#print axioms Relay.Interleaved.Cost.follow
#print axioms Relay.Interleaved.Cost.fork
#print axioms Relay.Interleaved.head
#print axioms Relay.Interleaved.fast
#print axioms Relay.Interleaved.Plan.extra
end Relay.Interleaved
