import F50ProjectLaw
import F50Failure

/- Observational completeness starts at the singleton domain. The full
   domain at a terminus of the path is specified, not only a subset. -/
namespace Fixed50.Projection
open Bare Relay Free Physical
open LeftmostH (Step)
open Relay.Focus (insert Schedule)
open Relay.Look (Label)
open Fixed50.View (W V target)
open Fixed50.PhysicalUnion (Published New atomic_W)
open Fixed50.FrontierProof (MapAt Ordered Pause)
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
variable {n : Nat} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {i : Bool} {z s r : Word} {e : Label n}
  {x y t a b : Tree} {l k : List Tree} {J K : List Word} {U : MapAt n}

def atRoot (p : Fin n) (z : Word) : MapAt n :=
  fun s => if s=[] then some (Contract.input (ROM.zero p) z,none) else none
def reaches (n : Nat) (x : Tree) (J : List Word) (U : MapAt n) :=
  ∃ l y, Log n x l y J ∧ W n y=U

theorem initial (p : Fin n) (M : ROM.Machine n) (z : Word) :
    W n (atInput p M z)=atRoot p z ∧ V n (atInput p M z)=atRoot p z := by
  let r : Path (atInput p M z) (atInput p M z) := .nil _
  have g : ∀ s, s≠[] → V n (atInput p M z) s=none ∧ W n (atInput p M z) s=none :=
    fun s k => ⟨((InnerProof.blind p M z 0).2.2 s k).1,((InnerProof.blind p M z 0).2.2 s k).2.1⟩
  have b := View.root r
  constructor
  · funext s
    by_cases h : s=[]
    · subst s
      exact Journal.contains (Screen.renamed p M z) r _ _ b
    · rw [atRoot,ite_eq_right h]
      exact (g s h).2
  · funext s
    by_cases h : s=[]
    · subst s
      exact b
    · rw [atRoot,ite_eq_right h]
      exact (g s h).1

theorem complete (p : Fin n) (M : ROM.Machine n) (z : Word) (J : List Word) (U : MapAt n) :
    reaches n (atInput p M z) J U ↔
      Schedule (Numbering.normalized p M) (atRoot p z) J U := by
  rw [← (initial p M z).1]
  exact (languages (.nil (atInput p M z))).symm

theorem sameFuture (h : Path (atInput p M z) x) (q : Path (atInput p M z) y)
    (g : W n x=W n y) (J : List Word) (U : MapAt n) :
    reaches n x J U ↔ reaches n y J U := by
  unfold reaches
  rw [← languages h,← languages q,g]

theorem silentFuture (h : Path (atInput p M z) x) (q : Path x y) (g : W n y=W n x) :
    ∀ J U, reaches n x J U ↔ reaches n y J U :=
  sameFuture h (h.trans q) g.symm

theorem one (h : Path (atInput p M z) x) (r : W n x s=some (c,none))
    (d : W n x (s++[i])=none) :
    ∃ a b, Pause n x a ∧ Step a b ∧ W n a (s++[i])=none ∧
      W n b=insert (W n x) (s++[i]) (Report.action (Numbering.normalized p M) i c) ∧
      V n b=W n b :=
  FrontierProof.singleton h r d

#print axioms Fixed50.Projection.initial
#print axioms Fixed50.Projection.complete
#print axioms Fixed50.Projection.sameFuture
#print axioms Fixed50.Projection.silentFuture
#print axioms Fixed50.Projection.one
end Fixed50.Projection
