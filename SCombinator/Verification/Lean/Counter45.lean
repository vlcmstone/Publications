import Std
/- Draft, Lean 4.36 target. No mathlib dependency. The two namespaces are
   deliberately separate until the refinement lemma has been checked. -/
namespace Cost45
structure Profile where
  top : Nat
  tail : List Nat

def weight : List Nat → Nat
  | [] => 0
  | x :: xs => x + weight xs

def phi (p : Profile) := p.top + weight p.tail

-- D-costs include a final sentinel. The current value is tail.length.
inductive Edge : Profile → Nat → Profile → Prop where
  | inc (d : Nat) (r : List Nat) :
      Edge ⟨d,r⟩ 36 ⟨11,(d+11)::r⟩
  | dec (d u : Nat) (r : List Nat) :
      Edge ⟨d,u::r⟩ (83+d) ⟨u+29,r⟩
  | decZero (d : Nat) : Edge ⟨d,[]⟩ (221+d) ⟨9,[]⟩
  | peek (d u : Nat) (r : List Nat) :
      Edge ⟨d,u::r⟩ (104+d) ⟨11,(u+29)::r⟩
  | peekZero (d : Nat) : Edge ⟨d,[]⟩ (242+d) ⟨9,[]⟩

theorem single {p q : Profile} {c : Nat} (h : Edge p c q) :
    c + phi q ≤ 251 + phi p := by
  cases h <;> simp [phi, weight] <;> omega

inductive Trace : Profile → Nat → Nat → Profile → Prop where
  | nil (p) : Trace p 0 0 p
  | cons {p q r c n m} : Edge p c q → Trace q n m r → Trace p (n+1) (c+m) r

theorem amortized {p q : Profile} {k c : Nat} (h : Trace p k c q) :
    c + phi q ≤ 251*k + phi p := by
  induction h with
  | nil => simp
  | cons edge _ ih =>
    have hstep := single edge
    omega
#print axioms amortized
end Cost45

namespace Head45
inductive Term where
  | S
  | atom (n : Nat)
  | ap (l r : Term)
open Term
infixl:70 " ⬝ " => Term.ap

def spine : Term → List Term → Term × List Term
  | ap l r, xs => spine l (r::xs)
  | a, xs => (a,xs)

def run : Nat → Term × List Term → Option (Term × List Term)
  | 0, st => some st
  | n+1, (S,f::g::x::xs) => run n (spine f (x::ap g x::xs))
  | Nat.succ _, _ => none

def t (x : Term) := S ⬝ S ⬝ x
def w := S ⬝ (S ⬝ (S ⬝ S))
def d (x : Term) := S ⬝ (w ⬝ x)
def delta (a : Term) := S ⬝ (S ⬝ (S ⬝ a))
def cell (a x : Term) := delta a ⬝ t (S ⬝ x)
def view (x r : Term) := r ⬝ (t (S ⬝ x) ⬝ r)

-- Concrete open-head calculations preserve the untouched outer stack.
theorem enter (a x r : Term) (xs : List Term) :
    run 3 (spine (cell a x ⬝ r) xs) =
    some (spine a (view x r :: ((t (S ⬝ x) ⬝ r) ⬝ view x r) :: xs)) := by
  rfl

def f0 := S ⬝ S ⬝ S
def n0 := S ⬝ (S ⬝ S) ⬝ S
def o := S ⬝ f0 ⬝ (S ⬝ S)
def j := S ⬝ (S ⬝ (f0 ⬝ (S ⬝ (S ⬝ S)))) ⬝ (S ⬝ n0)
def install (k : Term) : List Term → Term
  | [] => k
  | a::r => S ⬝ (S ⬝ install k r) ⬝ a
def row (a : Term) := [S,S ⬝ S,delta a]
def pop := install (S ⬝ n0 ⬝ S) [w]
def push := install o (row o)
def plain (a b : Term) := t (S ⬝ a) ⬝ t b
def nextZero (b : Term) := install o (row j ++ [S ⬝ S,t (S ⬝ b)])
def fused (a b : Term) :=
  cell pop (cell push (plain a (cell o (nextZero b))))

def observe (k : Nat) (g : Term) : Option Nat :=
  match run k (spine (fused (atom 1) (atom 2) ⬝ t (cell g (atom 3))) []) with
  | some (atom i, ap (ap S S) _ :: _) => some i
  | _ => none

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
theorem positive : observe 104 o = some 1 := by rfl
theorem zero : observe 242 j = some 2 := by rfl
#print axioms positive
#print axioms zero
end Head45
