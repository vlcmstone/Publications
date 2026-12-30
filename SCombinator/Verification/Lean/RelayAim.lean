import RelayClarity

/- A local search tests its input before taking any step. It stops at
   the first positive 8, including a cut still waiting for its split,
   and also at On in the absence of an 8. -/
namespace Relay.Early
open Bare Bare.Tree Free
open Look (scan arms)
open SignalPath (Next)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {x y z a b d : Tree} {p q : List Nat} {n k : Nat}

def Clear (x : Tree) := (scan x).2=none ∧ ¬Beacon.On x
def Opened (x : Tree) := ∃ a b, arms (scan x).2=some (a,b)
def Ready (x : Tree) := Three x ∨ Opened x ∨ ((scan x).2=none ∧ Beacon.On x)

theorem Ready.stop (h : Ready x) : ¬ Clear x := by
  rintro ⟨e,g⟩
  rcases h with ⟨_,_,_,f⟩|⟨_,_,f⟩|⟨_,f⟩
  · rw [e] at f;contradiction
  · rw [e] at f;contradiction
  · exact g f

inductive Seek : Tree → Tree → Prop where
  | stop {x : Tree} : ¬Clear x → Seek x x
  | more {x y z : Tree} : Clear x → H x=some y → Seek y z → Seek x z

theorem Seek.path (h : Seek x y) : Path x y := by
  induction h with
  | stop => exact .nil _
  | more _ e _ ih => exact .more (headStep e) ih

theorem Seek.last (h : Seek x y) : ¬ Clear y := by
  induction h with
  | stop a => exact a
  | more _ _ _ ih => exact ih

theorem Seek.unique (h : Seek x y) (k : Seek x z) : y=z := by
  induction h generalizing z with
  | stop a =>
    cases k with
    | stop => rfl
    | more b => exact (a b).elim
  | more a f _ ih =>
    cases k with
    | stop b => exact (b a).elim
    | more _ e t => rw [e] at f;cases f;exact ih t

/-- Executable search with a bound on the number of contractions.
    Even with no fuel, an initial observation is returned. -/
def search : Nat → Tree → Option Tree
  | 0,x => if (scan x).2=none ∧ Beacon.flag ∉ (args x []).drop 2 then none else some x
  | n+1,x => if (scan x).2=none ∧ Beacon.flag ∉ (args x []).drop 2 then
      (H x).bind (search n) else some x

theorem searchOK (e : search n x=some y) : Seek x y := by
  induction n generalizing x with
  | zero =>
    rw [search] at e
    split at e
    · contradiction
    · cases e;exact .stop (by assumption)
  | succ n ih =>
    rw [search] at e
    split at e
    · rename_i h
      cases g : H x with
      | none => rw [g] at e;contradiction
      | some a => rw [g] at e;exact .more h g (ih e)
    · cases e;exact .stop (by assumption)

theorem Seek.fuel (h : Seek x y) : ∃ m, ∀ n ≥ m, search n x=some y := by
  induction h with
  | stop a =>
    unfold Clear Beacon.On at a
    exact ⟨0,fun n _ => by cases n <;> rw [search,ite_eq_right a]⟩
  | more a e _ ih =>
    obtain ⟨k,d⟩ := ih
    refine ⟨k+1,?_⟩
    rintro (_|n) h
    · contradiction
    · unfold Clear Beacon.On at a
      rw [search,ite_eq_left a,e]
      exact d n (Nat.le_of_succ_le_succ h)

def Good (x : Tree) :=
  ∀ y, Path x y → (∃ z, Seek y z) ∧
    (Ready y ∨ ∀ a, Rel (args y []) (args a []) → Clear a)

theorem Good.down (g : Good x) (h : Path x y) : Good y :=
  fun _ d => g _ (h.trans d)

theorem Good.ready (g : Good x) (s : Seek x y) : Ready y := by
  rcases (g y s.path).2 with q|q
  · exact q
  · exact (s.last (q y (same _))).elim

theorem allReady (g : ∀ t, Path x t → Ready t) : Good x :=
  fun _ p => ⟨⟨_,.stop (g _ p).stop⟩,.inl (g _ p)⟩

def Uniform (x : Tree) :=
  (∀ a, Rel (args x []) (args a []) → (scan a).2=none) ∨
  (∀ a, Rel (args x []) (args a []) → Three a)

theorem before (e : H x=some y) (u : Uniform x) (g : Good y) : Good x := by
  intro t h
  rcases Cone.splitPath h with r|⟨_,i,d⟩
  · by_cases s : Clear t
    · obtain ⟨z,k,f⟩ := Beacon.pushH r e
      obtain ⟨w,j⟩ := (g _ f).1
      refine ⟨⟨w,.more s k j⟩,.inr ?_⟩
      intro a m
      refine ⟨?_,fun b => s.2 ((Beacon.transport m 2).mpr b)⟩
      rcases u with o|o
      · exact o _ (Cone.compose r m)
      · obtain ⟨_,_,_,b⟩ := o _ r
        rw [s.1] at b;contradiction
    · refine ⟨⟨_,.stop s⟩,.inl ?_⟩
      rcases u with o|o
      · exact .inr (.inr ⟨o _ r,Classical.byContradiction (fun f => s ⟨o _ r,f⟩)⟩)
      · exact .inl (o _ r)
  · rw [e] at i;cases i;exact g _ d

theorem Precise.uniform (g : Precise p x) : Uniform x := by
  rcases g with h|h
  · exact .inl (fun _ f => (h _ f).2)
  · exact .inr (fun _ f => (h _ f).2)

theorem Tour.good (h : Tour p q x y) (g : Good y) : Good x := by
  induction h with
  | nil => exact g
  | go e _ f _ ih => exact before e f.uniform (ih g)

/-- A search reaching an already split pair projects along any path.
    Stability of the endpoint is kept explicit. -/
theorem Seek.project (s : Seek x y) (g : Good x) (p : Path x z)
    (r : ∀ t, Path y t → Opened t) : ∃ t, Seek z t ∧ Path y t := by
  induction s generalizing z with
  | stop =>
    exact ⟨z,.stop (Ready.stop (.inr (.inl (r z p)))),p⟩
  | more a e _ ih =>
    have k := g.down (.more (headStep e) (.nil _))
    rcases Cone.splitPath p with u|⟨_,d,f⟩
    · obtain ⟨_,j,h⟩ := Beacon.pushH u e
      obtain ⟨_,f,b⟩ := ih k h r
      rcases (g _ (.nil _)).2 with q|q
      · exact (q.stop a).elim
      · exact ⟨_,.more (q _ u) j f,b⟩
    · rw [e] at d;cases d;exact ih k f r

#print axioms Relay.Early.Seek.unique
#print axioms Relay.Early.searchOK
#print axioms Relay.Early.Seek.fuel
#print axioms Relay.Early.Good.ready
#print axioms Relay.Early.Tour.good
#print axioms Relay.Early.Seek.project
end Relay.Early
