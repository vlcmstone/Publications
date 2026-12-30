import F50HorizonRun

/- Whole histories, including the final root state on a terminating path.
   A productive prefix accounts for every step. An untouched suffix acts
   by one transformation on the state space, constant over time. -/
namespace Fixed50.Histories
open Bare Bare.Tree Relay Free
open Fixed50.Returns (pair call)
open Fixed50.Horizon (fifth tiny)
open Contract (chain)
open Relay.Fibre (Live)
open Growth (leaves)
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {a b x y : Tree} {p q l r : List Tree} {i j : Nat} {Q : Type}

structure Reader (Q : Type) where
  start : Q
  join : Q → Q → Q

def root (A : Reader Q) : Tree → Q
  | S => A.start
  | app f g => A.join (root A f) (root A g)

def acts (A : Reader Q) (r : List Tree) (v : Q) : Q :=
  r.foldl (fun u t => A.join u (root A t)) v

theorem action (A : Reader Q) (x : Tree) (r : List Tree) :
    root A (chain x r) = acts A r (root A x) := by
  induction r generalizing x with
  | nil => rfl
  | cons t r ih => exact ih (app x t)

abbrev Trace (Q : Type) := Nat → Option (Q × Option Nat)
def code (A : Reader Q) (f : Q → Q) (x : Tree) : Trace Q := fun n =>
  (orbit x n).map fun t => (f (root A t),(H t).map fun u => leaves u - leaves t)

def seen (A : Reader Q) : Tree → Trace Q := code A id

theorem commute (r : List Tree) (g : orbit x i=some y) :
    orbit (chain x r) i=some (chain y r) := by
  induction i generalizing x y with
  | zero =>
    have e : x=y := Option.some.inj g
    subst y
    rfl
  | succ i ih =>
    rw [orbit] at g ⊢
    cases t : orbit x i with
    | none => rw [t] at g;contradiction
    | some z =>
      rw [t] at g
      rw [ih t]
      exact (Growth.delta (show H z=some y from g) r).1

theorem suffix (A : Reader Q) (x : Tree) (r : List Tree)
    (e : r=[] ∨ Live x) :
    seen A (chain x r) = code A (acts A r) x := by
  rcases e with rfl|e
  · rfl
  funext n
  obtain ⟨z,t⟩ := e n
  have hz : ∃ v, H z = some v := by
    obtain ⟨v,k⟩ := e (n+1)
    rw [orbit,t] at k
    exact ⟨v,k⟩
  obtain ⟨v,g⟩ := hz
  have d : leaves (chain v r) - leaves (chain z r) = leaves v - leaves z := by
    rw [Growth.rest,Growth.rest];omega
  unfold seen code
  rw [commute r t,t]
  simp only [Option.map_some,(Growth.delta g r).1,g,action,d,id_eq]

def pad (p : List Tree) (k : Nat) (q : List Tree) :=
  (p ++ List.replicate k S) ++ q

theorem one (b x : Tree) (l : List Tree) :
    H (chain (pair S b) (x::l))=some (chain (pair x (app b x)) l) :=
  (Growth.delta (show H (call S b x) = some (pair x (app b x)) from rfl) l).1

theorem later (k : Nat) (h : x ≠ S) (d : 4 < l.length) (b : Tree) :
    Live (chain (pair S b) (List.replicate k S ++ x::l)) := by
  induction k generalizing b with
  | zero =>
    exact (fifth (b:=app b x) h d).up (.more (headStep (one b x l)) (.nil _))
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append]
    exact (ih (app b S)).up (.more (headStep (one b S _)) (.nil _))

#print axioms Fixed50.Histories.action
#print axioms Fixed50.Histories.commute
#print axioms Fixed50.Histories.suffix
#print axioms Fixed50.Histories.one
#print axioms Fixed50.Histories.later
end Fixed50.Histories
