import F50Responses
import RelayLedger

/- A test context detects Boolean exits, even if the two implementations of
   a right stack have unrelated list descriptions. It is not part of the
   seed, detector, clock or construction. -/
namespace Fixed50.ProbeExit
open Bare Bare.Tree Relay Drive Engine Stacks Growth
open Contract (chain argsChain)
open Machine (Large Eval)
open _root_.Relay.Ledger (response)
open Fixed50.Responses (Reply)
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {a y z k p q : Tree} {l r w o : List Tree} {b c : Bool} {n m : Nat}

def barrier : Tree := OutputGuard.F ⊛ S

theorem admissible : Big barrier := by
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_⟩,?_⟩
  · exact ⟨Well.eff.1.1,Lock.init.1,fun _ => Or.inr rfl,fun _ e => by cases e⟩
  · intro i e; cases e
  · intro i e; cases e
  · intro i e; cases e
  · exact ⟨Well.eff.2,Well.atom.2,fun e => by cases e⟩
  · intro e; cases e

theorem flat (a : Tree) (r : List Tree) :
    ¬ broad 2 (chain (barrier ⊛ a) r) := by
  unfold broad third
  rw [argsChain]
  change ¬ 2 ≤ 1
  decide

/-- An orbit of positive steps has at most one first nonpositive boundary.
    No bound or comparison on the length of the two derivations is needed. -/
theorem boundary (g : LargePath 2 n a y) (h : LargePath 2 m a z)
    (u : ¬ broad 2 y) (v : ¬ broad 2 z) : y = z := by
  induction g generalizing m with
  | nil =>
    cases h with
    | nil => rfl
    | go _ d _ => exact (u d).elim
  | go f d _ ih =>
    cases h with
    | nil => exact (v d).elim
    | go f' _ h' =>
      have e := Option.some.inj (f.symm.trans f')
      cases e
      exact ih h' u

theorem spine {x x' : Tree} {r r' : List Tree}
    (e : chain (a ⊛ x) r = chain (a ⊛ x') r') : x = x' ∧ r = r' := by
  have j := congrArg (fun t => args t []) e
  change args (chain (a ⊛ x) r) [] = args (chain (a ⊛ x') r') [] at j
  rw [argsChain,argsChain,List.append_nil,List.append_nil] at j
  have f : args a [] ++ x::r = args a [] ++ x'::r' :=
    (BinaryShell.argCat a [] (x::r)).symm.trans (j.trans (BinaryShell.argCat a [] (x'::r')))
  exact List.cons.inj (List.append_cancel_left f)

theorem agree (g : Runs a (barrier ⊛ response p y b))
    (h : Runs a (barrier ⊛ response q z c)) : b = c := by
  obtain ⟨_,r,_,t⟩ := g
  obtain ⟨_,s,_,u⟩ := h
  have e := (spine (boundary t u (flat _ r) (flat _ s))).1
  cases b <;> cases c <;> first | rfl | cases e

theorem left (u : Large l) : Stack .left barrier l (Input.load l barrier) := by
  induction l with
  | nil => exact .nil admissible (.refl _ _)
  | cons h l ih =>
    exact (ih (fun t m => u t (List.mem_cons_of_mem _ m))).push (u h (by simp))

def test (k : Tree) (l : List Tree) (z : Tree) :=
  k ⊛ view (Input.load l barrier) (t z)

theorem expose (bp : Big p) (u : Large l) (d : Eval k l r b o)
    (v : Stack .right (Orientation.bottom p) r z) :
    ∃ y, Runs (test k l z) (barrier ⊛ response p y b) := by
  have s := left u
  have g := s.size
  have a := v.size
  have i := bv g (bt a)
  have f : Stack .left barrier l (view (Input.load l barrier) (t z)) :=
    s.shift i ⟨fun _ j => ⟨_,move9 g a j⟩,fun _ _ m j => ⟨_,move10 g a j m⟩⟩
  have h : Stack .right (Orientation.bottom p) r (view (Input.load l barrier) (t z)) :=
    v.shift i ⟨fun _ j => ⟨_,move11 g a j⟩,fun _ j => ⟨_,move12 g a j⟩⟩
  have e := Machine.physical bp d f h
  cases b with
  | false =>
    obtain ⟨y,_,j⟩ := e
    exact ⟨y,j⟩
  | true =>
    obtain ⟨_,y,_,j⟩ := e
    exact ⟨y,j⟩

def Compatible (r w : List Tree) : Prop :=
  ∀ {k l b c}, Large l → Reply r k l b → Reply w k l c → b = c

/-- The contexts need not use the same bottom program. This result is an
    agreement of completed queries, not equality of stacks or termination
    on arbitrary queries. -/
theorem compatible (bp : Big p) (bq : Big q)
    (s : Stack .right (Orientation.bottom p) r z)
    (h : Stack .right (Orientation.bottom q) w z) : Compatible r w := by
  intro k l b c u f g
  obtain ⟨_,d⟩ := f
  obtain ⟨_,e⟩ := g
  obtain ⟨_,v⟩ := expose bp u d s
  obtain ⟨_,v'⟩ := expose bq u e h
  exact agree v v'

theorem symm (u : Compatible r w) : Compatible w r :=
  fun l p q => (u l q p).symm

#print axioms Fixed50.ProbeExit.admissible
#print axioms Fixed50.ProbeExit.flat
#print axioms Fixed50.ProbeExit.boundary
#print axioms Fixed50.ProbeExit.spine
#print axioms Fixed50.ProbeExit.agree
#print axioms Fixed50.ProbeExit.left
#print axioms Fixed50.ProbeExit.expose
#print axioms Fixed50.ProbeExit.compatible
#print axioms Fixed50.ProbeExit.symm
end Fixed50.ProbeExit
