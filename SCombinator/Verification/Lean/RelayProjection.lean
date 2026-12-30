import GrowthLaw

/- No normalisation or cofinality hypothesis. A development inside a zone may
   pay for a head contraction. Every other head contraction is copied on the
   lower line. Reference terms are fixed at the start of this local descent. -/
namespace Relay.Projection
open Bare Bare.Tree Free Contract
set_option maxHeartbeats 1300000

inductive PartOf (r : Tree) : Tree → Prop
 | self : PartOf r r
 | left {a b} : PartOf r (app a b) → PartOf r a
 | right {a b} : PartOf r (app a b) → PartOf r b

inductive Zone (r : Tree) : Tree → Tree → Prop
 | copy {a b} : PartOf r b → Path a b → Zone r a b
 | leaf : Zone r S S
 | joint {a b x y} : Zone r a b → Zone r x y → Zone r (app a x) (app b y)

inductive Fields (r : Tree) : List Tree → List Tree → Prop
 | nil : Fields r [] []
 | cons {x y l m} : Zone r x y → Fields r l m → Fields r (x::l) (y::m)

variable {r a b c a' b' x y : Tree} {l m : List Tree}

theorem Zone.path (h : Zone r a b) : Path a b := by
  induction h with
  | copy _ p => exact p
  | leaf => exact .nil _
  | joint _ _ i j => exact i.pair j

theorem Fields.lift (t : Fields r l m) (p : Zone r a b) :
    Zone r (chain a l) (chain b m) := by
  induction t generalizing a b with
  | nil => exact p
  | cons f _ ih => exact ih (p.joint f)

theorem Fields.last (t : Fields r l m) (p : Zone r a b) :
    Fields r (l++[a]) (m++[b]) := by
  induction t with
  | nil => exact .cons p .nil
  | cons f _ ih => exact .cons f ih

theorem below (h : PartOf r b) (p : ∀ t ∈ m, PartOf r t) :
    ∀ t ∈ args b m, PartOf r t := by
  induction b generalizing m with
  | S => exact p
  | app f z ih _ =>
    apply ih h.left
    intro t ht
    rcases List.mem_cons.mp ht with rfl|e
    · exact h.right
    · exact p _ e

theorem splitFields (k : Rel l m) (h : ∀ t ∈ m, PartOf r t) : Fields r l m := by
  induction k with
  | nil => exact .nil
  | cons f _ ih =>
    exact .cons (.copy (h _ (by simp)) f) (ih (fun t p => h t (List.mem_cons_of_mem _ p)))

theorem initial (k : Rel (args a []) (args b [])) :
    Fields b (args a []) (args b []) :=
  splitFields k (below .self (by simp))

def Column (r a b : Tree) := Fields r (args a []) (args b [])
theorem Column.zone (k : Column r a b) : Zone r a b := by
  have t := Fields.lift k (.leaf (r:=r))
  have g (t : Tree) : chain S (args t []) = t := Contract.build t []
  rwa [g,g] at t

theorem Column.extend (k : Column r a b) (p : Zone r x y) :
    Column r (app a x) (app b y) := by
  have f (t z : Tree) : args (app t z) [] = args t [] ++ [z] := by
    change args t ([]++[z]) = _
    exact BinaryShell.argCat t [] [z]
  unfold Column
  rw [f,f]
  exact Fields.last k p

/-- Only zones can pay for a head step. Otherwise split them as far as
    necessary to expose the full column of both terms. -/
theorem expose (z : Zone r a b) :
    Column r a b ∨ ∃ u, H a = some u ∧ Zone r u b := by
  induction z with
  | copy h p =>
    rcases Cone.splitPath p with k|⟨u,e,g⟩
    · exact .inl (splitFields k (below h (by simp)))
    · exact .inr ⟨u,e,.copy h g⟩
  | leaf => exact .inl Fields.nil
  | @joint f g x y _ q ih _ =>
    rcases ih with k|⟨u,e,g⟩
    · exact .inl (k.extend q)
    · exact .inr ⟨app u x,(Growth.delta e [x]).1,g.joint q⟩

/-- An exposed step copies the third zone twice, without identifying future
    reductions of the two occurrences. The three constructors are common. -/
theorem exposed (k : Column r a b) (e : H a = some c) :
    ∃ d, H b = some d ∧ Zone r c d := by
  unfold Column at k
  unfold H at *
  generalize args a [] = s at *
  generalize args b [] = t at *
  cases k with
  | nil => contradiction
  | cons f k =>
    cases k with
    | nil => contradiction
    | cons g k =>
      cases k with
      | nil => contradiction
      | cons x q =>
        cases e
        exact ⟨_,rfl,q.lift ((f.joint x).joint (g.joint x))⟩

theorem step (z : Zone r a b) (e : H a = some c) :
    Zone r c b ∨ ∃ d, H b = some d ∧ Zone r c d := by
  rcases expose z with k|⟨u,h,g⟩
  · exact .inr (exposed k e)
  · rw [e] at h; cases h; exact .inl g

theorem interval {n : Nat} (z : Zone r a b) (e : orbit a n = some c) :
    ∃ j d, j ≤ n ∧ orbit b j = some d ∧ Zone r c d := by
  induction n generalizing c with
  | zero => simp [orbit] at e; subst c; exact ⟨0,b,Nat.le_refl _,rfl,z⟩
  | succ n ih =>
    rw [orbit] at e
    cases t : orbit a n with
    | none => rw [t] at e; contradiction
    | some u =>
      rw [t] at e
      obtain ⟨j,d,h,k,g⟩ := ih t
      rcases step g e with p|⟨w,f,p⟩
      · exact ⟨j,d,by omega,k,p⟩
      · exact ⟨j+1,w,by omega,by rw [orbit,k];exact f,p⟩

/-- The first head step after a chronological factorisation really advances
    the upper index. Internal steps only change the vertical development. -/
theorem advance (k : Rel (args a []) (args b [])) (e : H b = some c) :
    ∃ i d, 0<i ∧ orbit a i = some d ∧ Rel (args d []) (args c []) := by
  obtain ⟨_,h,g⟩ := commute k e
  obtain ⟨j,d,t,z⟩ := Cone.factorAll g
  exact ⟨j+1,d,Nat.succ_pos _,by rw [Free.shift h];exact t,z⟩

theorem productive (p : Path a b) (h : ∀ i, ∃ t, orbit a i = some t) :
    ∃ u, H b = some u := by
  obtain ⟨i,f,g,k⟩ := Cone.factorAll p
  obtain ⟨t,e⟩ := h (i+1)
  rw [orbit,g] at e
  obtain ⟨u,w,_⟩ := Beacon.pushH k (c:=t) e
  exact ⟨u,w⟩

end Relay.Projection
#print axioms Relay.Projection.initial
#print axioms Relay.Projection.Column.zone
#print axioms Relay.Projection.exposed
#print axioms Relay.Projection.interval
#print axioms Relay.Projection.advance
#print axioms Relay.Projection.productive
