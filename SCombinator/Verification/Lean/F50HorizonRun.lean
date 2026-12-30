import F50HorizonReal

/- The height of the continuation and the number of compound letters
   are two different budgets. No class automaton or native evaluation. -/
namespace Fixed50.Horizon
open Bare hiding D
open Bare.Tree Relay LeftmostH
open Fixed50.Returns (D P R ne two pair call inclusion second separate blocked_pair)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {a b d t x y p q u v i j : Tree} {n : Nat}

open Contract (chain)

def One (a b : Tree) := a ≠ S ∧ b ≠ S ∧ b ≠ tiny
def Two (a b : Tree) := Lg a ∧ a ≠ double ∧ b ≠ S ∧ (D a → Lg b)
def Three (a b : Tree) := Strong a ∧ Heavy b

theorem asR (e : Arrive (call a b x) p q) : R a b x p q := by
  obtain ⟨_,u⟩ := e
  exact inclusion u

theorem first (h : a ≠ S) (e : R a b x p q) : One p q := by
  have w := nonempty e (.inl h)
  obtain ⟨z,t⟩ := finalArg e
  exact ⟨w,second e,fun f => w (app.inj (t.symm.trans f)).2⟩

theorem nextTwo (g : One a b) (e : R a b x p q) : Two p q := by
  obtain ⟨d,k⟩ := firstLarge e g.1 g.2.1
  refine ⟨d,k g.2.2,second e,?_⟩
  intro u
  obtain ⟨z,rfl⟩ := finalArg e
  by_cases f : z=S
  · subst z; exact .inr ⟨_,u,rfl⟩
  · exact .inl (two f p)

theorem nextThree (g : Two a b) (e : Arrive (call a b x) p q) : Three p q := by
  rcases g with ⟨k|k,d,h,s⟩
  · rcases alternatives k h e with ⟨_,rfl,_,j⟩|⟨c,t,_⟩
    · exact ⟨lastS (s k),j d⟩
    · exact ⟨c.strong,t⟩
  · obtain ⟨l,r⟩ := unaryHeavy (asR e) k h
    exact ⟨l.small.strong,r⟩

theorem nextFour (g : Three a b) (e : Arrive (call a b x) p q) : Shut p ∧ q ≠ S := by
  refine ⟨?_,second (asR e)⟩
  rcases alternatives g.1.1 (ne g.2.small.wide) e with ⟨_,rfl,_⟩|⟨_,_,w⟩
  · exact g.2.shut.extend S
  · exact (w g.1).shut

inductive Runs : Tree → Tree → List Tree → Prop where
  | nil (a b : Tree) : Runs a b []
  | cons {a b x p q : Tree} {l : List Tree} : Arrive (call a b x) p q → Runs p q l → Runs a b (x::l)

variable {l : List Tree}

theorem splitSuffix (w : D t) (e : orbit (chain t l) n=some (pair p q)) :
    ∃ i j, Arrive t i j ∧ Arrive (chain (pair i j) l) p q := by
  induction n generalizing t with
  | zero =>
    have h : chain t l=pair p q := by simpa [orbit] using e
    have d := width t l
    rw [h] at d
    simp only [pair,ar] at d
    unfold D at w
    have c : l.length=0 := by omega
    obtain rfl := List.length_eq_zero_iff.mp c
    exact ⟨p,q,⟨0,e⟩,0,rfl⟩
  | succ n ih =>
    cases c : H t with
    | none =>
      obtain ⟨i,j,rfl⟩ := Returns.halt w c
      exact ⟨i,j,⟨0,rfl⟩,_,e⟩
    | some z =>
      rw [Free.shift (Growth.delta c l).1] at e
      obtain ⟨i,j,⟨m,r⟩,u⟩ := ih (Returns.preserve (Free.headStep c) w) e
      exact ⟨i,j,⟨m+1,by rw [Free.shift c]; exact r⟩,u⟩

theorem runOf (e : Arrive (chain (pair a b) l) p q) : Runs a b l := by
  induction l generalizing a b with
  | nil => exact .nil _ _
  | cons x l ih =>
    obtain ⟨n,k⟩ := e
    have w : D (call a b x) := by simp [D,call,pair,ar]
    obtain ⟨i,j,f,g⟩ := splitSuffix (l:=l) (n:=n) (p:=p) (q:=q) w k
    exact .cons f (ih g)

theorem noneLeft (f : Shut a) (g : b ≠ S) (e : Runs a b l) : l=[] := by
  cases e with
  | nil => rfl
  | cons r => exact (blocked f g r).elim

theorem four (f : a ≠ S) (e : Runs a b l) : l.length ≤ 4 := by
  cases e with
  | nil => simp
  | cons a₁ e =>
    have one := first f (asR a₁)
    cases e with
    | nil => simp
    | cons a₂ e =>
      have two := nextTwo one (asR a₂)
      cases e with
      | nil => simp
      | cons a₃ e =>
        have three := nextThree two a₃
        cases e with
        | nil => simp
        | cons a₄ e =>
          obtain ⟨m,n⟩ := nextFour three a₄
          rw [noneLeft m n e]; simp

theorem fifth (f : a ≠ S) (c : 4 < l.length) :
    Fibre.Live (chain (pair a b) l) := by
  apply Returns.keepsGoing (by simp only [D,width,pair,ar]; omega)
  intro n p q e
  exact Nat.not_lt_of_ge (four f (runOf (l:=l) (b:=b) (p:=p) (q:=q) ⟨n,e⟩)) c

#print axioms Fixed50.Horizon.asR
#print axioms Fixed50.Horizon.first
#print axioms Fixed50.Horizon.nextTwo
#print axioms Fixed50.Horizon.nextThree
#print axioms Fixed50.Horizon.nextFour
#print axioms Fixed50.Horizon.splitSuffix
#print axioms Fixed50.Horizon.runOf
#print axioms Fixed50.Horizon.noneLeft
#print axioms Fixed50.Horizon.four
#print axioms Fixed50.Horizon.fifth
end Fixed50.Horizon
