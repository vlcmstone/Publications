import F50Return

/- Direct obstruction. Only the facts in this file and the next one use
   the over-approximation R in place of actual successful computations. -/
namespace Fixed50.Horizon
open Bare hiding D
open Bare.Tree Relay LeftmostH
open Fixed50.Returns (D P R ne two pair call inclusion second separate blocked_pair)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {a b d t x y p q u v i j : Tree} {n : Nat}

def tiny := app S S
def double := app tiny S
def E (x : Tree) := ∃ i j, i ≠ S ∧ j ≠ S ∧ x=app i j
def Heavy (x : Tree) := ∃ i j, D i ∧ j ≠ S ∧ x=app i j
def Lg (x : Tree) := D x ∨ P x

theorem E.wide (h : E x) : D x := by
  obtain ⟨i,j,f,_,rfl⟩ := h
  exact two f j

theorem E.notDouble (h : E x) : x ≠ double := by
  obtain ⟨i,j,_,g,rfl⟩ := h
  exact fun e => g (app.inj e).2

theorem Heavy.small (h : Heavy x) : E x := by
  obtain ⟨i,j,f,g,rfl⟩ := h
  exact ⟨i,j,ne f,g,rfl⟩

theorem nonTiny (a : Lg x) : x ≠ tiny := by
  rintro h
  subst x
  rcases a with c|⟨d,k,e⟩
  · simp [D,tiny,ar] at c
  · exact ne k (app.inj e).2.symm

theorem present (h : Lg x) : x ≠ S := by
  rcases h with d|⟨_,_,rfl⟩
  · exact ne d
  · simp

theorem finalArg (e : R a b x p q) : ∃ w, q=app w p := by
  induction e with
  | leaf => exact ⟨_,rfl⟩
  | unary _ ih => exact ih
  | wide _ _ _ _ ih => exact ih

theorem single (e : R S b x p q) : p=x ∧ q=app b x := by
  cases e with
  | leaf => exact ⟨rfl,rfl⟩
  | wide d => simp [D,ar] at d

theorem peel (e : R a b x p q) (h : a ≠ S) : ∃ u v, R u v (app b x) p q := by
  cases e with
  | leaf => contradiction
  | unary g => exact ⟨_,_,g⟩
  | wide _ _ g => exact ⟨_,_,g⟩

theorem nonempty (e : R a b x p q) (h : a ≠ S ∨ x ≠ S) : p ≠ S := by
  induction e with
  | leaf => exact h.resolve_left (by simp)
  | unary _ ih => exact ih (.inr (by simp))
  | wide _ _ _ _ ih => exact ih (.inr (by simp))

theorem thick (e : R a b x p q) (h : a ≠ S) (f : x ≠ S) :
    (E p ∧ E q) ∨ (a=tiny ∧ b=S ∧ p=app S x ∧ q=app x (app S x)) := by
  induction e with
  | leaf => contradiction
  | @unary d b x p q g ih =>
    by_cases ds : d=S
    · subst d
      obtain ⟨rfl,rfl⟩ := single g
      by_cases bs : b=S
      · subst b; exact .inr ⟨rfl,rfl,rfl,rfl⟩
      · exact .inl ⟨⟨_,_,bs,f,rfl⟩,⟨_,_,f,by simp,rfl⟩⟩
    · exact .inl ((ih ds (by simp)).resolve_right (fun k => f k.2.1))
  | @wide a b x p q i j u v d g _ _ ih =>
    have w := nonempty g (.inr f)
    exact .inl ((ih w (by simp)).resolve_right (fun k => second g k.2.1))

theorem firstLarge (e : R a b x p q) (h : a ≠ S) (f : b ≠ S) :
    Lg p ∧ (b ≠ tiny → p ≠ double) := by
  obtain ⟨u,v,k⟩ := peel e h
  by_cases z : u=S
  · subst u
    rw [(single k).1]
    exact ⟨.inl (two f x),fun l t => l (app.inj t).1⟩
  · rcases thick k z (by simp) with ⟨j,_⟩|⟨_,_,rfl,_⟩
    · exact ⟨.inl j.wide,fun _ => j.notDouble⟩
    · exact ⟨.inr ⟨_,two f x,rfl⟩,by simp [double,tiny]⟩

theorem bigLetter (e : R a b x p q) (h : a ≠ S) (f : b ≠ S) (d : D x) :
    E p ∧ Heavy q ∧ (a ≠ tiny ∨ D b → Heavy p) := by
  induction e with
  | leaf => contradiction
  | @unary z b x p q g ih =>
    by_cases u : z=S
    · subst z
      obtain ⟨rfl,rfl⟩ := single g
      refine ⟨⟨_,_,f,ne d,rfl⟩,⟨_,_,d,by simp,rfl⟩,?_⟩
      intro c
      exact ⟨_,_,c.resolve_left (fun k => k rfl),ne d,rfl⟩
    · obtain ⟨l,r,j⟩ := ih u (ne d) (two f x)
      exact ⟨l,r,fun _ => j (.inr d)⟩
  | @wide a b x p q i j u v k g t _ _ =>
    exact (blocked_pair (.wide k g t) f (.inl ⟨k,d⟩)).elim

#print axioms Fixed50.Horizon.E.wide
#print axioms Fixed50.Horizon.E.notDouble
#print axioms Fixed50.Horizon.Heavy.small
#print axioms Fixed50.Horizon.nonTiny
#print axioms Fixed50.Horizon.present
#print axioms Fixed50.Horizon.finalArg
#print axioms Fixed50.Horizon.single
#print axioms Fixed50.Horizon.peel
#print axioms Fixed50.Horizon.nonempty
#print axioms Fixed50.Horizon.thick
#print axioms Fixed50.Horizon.firstLarge
#print axioms Fixed50.Horizon.bigLetter
end Fixed50.Horizon
