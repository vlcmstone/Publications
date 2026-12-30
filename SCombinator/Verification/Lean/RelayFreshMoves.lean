import RelayFreshGrid
import RelayUnopened

/- Retain the same discarded suffix on the precise execution. On the
   projected side, carry its componentwise developments in the same order. -/
namespace Relay.Fresh
open Bare Bare.Tree Free Contract
open Debris (Silent Params)
open Veil (Steps)
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
variable {v : Env} {x y z a b : Tree} {n m : Nat} {q : Rule}
variable {l r s u : List Tree}

theorem concat (h : Rel l r) (g : Rel s u) : Rel (l++s) (r++u) := by
  induction h with
  | nil => exact g
  | cons p _ ih => exact .cons p ih

theorem concrete (h : Steps n x y) : orbit x n=some y := by
  induction h with
  | nil => rfl
  | go e _ _ _ ih => rw [Free.shift e]; exact ih

def Keeps (x y : Tree) (l : List Tree) :=
  ∀ a, Rim x a → ∃ b r, Path a (chain b r) ∧ Rim y b ∧ Rel l r

def Moves (n : Nat) (x y : Tree) := ∃ l, Silent l ∧ Steps n x (chain y l) ∧ Keeps x y l
def Runs (x y : Tree) := ∃ n, Moves n x y

theorem certified (h : RuleValid q) (c : clean q.input=q.input) (w : q.watch=.call)
    (d : Debris.verify q=true) (p : Params v) (k : Veil.audit q=true) :
    Moves q.steps (erase v q.input) (erase v q.output) := by
  obtain ⟨l,s,u⟩ := Veil.certified h d p k
  obtain ⟨r,_,t,g⟩ := project h c v
  have eq := tailEq (Option.some.inj ((concrete u).symm.trans t))
  subst r
  refine ⟨l,s,u,fun a f => ?_⟩
  obtain ⟨_,b,e,_,k,m,j⟩ := g a f
  rw [w] at j
  exact ⟨b,e,Free.path k,j,m⟩

theorem Keeps.trans (h : Keeps x y l) (g : Keeps y z s) : Keeps x z (s++l) := by
  intro a p
  obtain ⟨b,r,d,e,u⟩ := h a p
  obtain ⟨c,t,f,k,j⟩ := g b e
  exact ⟨c,t++r,by rw [← Growth.cat];exact d.trans (Free.under f (same r)),k,concat j u⟩

theorem Moves.thenDo (h : Moves n x y) (g : Moves m y z) : Moves (n+m) x z := by
  obtain ⟨l,c,t,i⟩ := h
  obtain ⟨r,d,u,j⟩ := g
  exact ⟨r++l,fun f e => (List.mem_append.mp e).elim (d f) (c f),
    by rw [← Growth.cat];exact t.trans (u.extra l),i.trans j⟩

theorem Moves.veil (h : Moves n x y) : Veil.Moves n x y := by
  obtain ⟨l,c,t,_⟩ := h
  exact ⟨l,c,t⟩

theorem Runs.refl (x : Tree) : Runs x x :=
  ⟨0,[],by simp [Silent],.nil _,fun a h => ⟨a,[],.nil _,h,.nil⟩⟩
theorem Runs.trans (h : Runs x y) (g : Runs y z) : Runs x z := by
  obtain ⟨_,i⟩ := h
  obtain ⟨_,j⟩ := g
  exact ⟨_,i.thenDo j⟩

#print axioms Relay.Fresh.certified
#print axioms Relay.Fresh.Keeps.trans
#print axioms Relay.Fresh.Moves.thenDo
#print axioms Relay.Fresh.Moves.veil
#print axioms Relay.Fresh.Runs.trans
end Relay.Fresh
