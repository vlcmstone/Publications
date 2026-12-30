import ArticleMain
import ArticleLayout
import ArticleConverse
import ArticleWitness

/- The physical input is determined before a relation is chosen.
   The remaining invariant starts at the computed tape. -/
namespace ArticleFinal
open Bare Relay Fixed50 Fixed50.Physical ArticleProducer ArticlePhysical ArticleWalk
open ArticleDispatch ArticleInitialize
open Nat.Partrec (Code)
noncomputable section

def AfterLoad : Prop :=
  ∀ n, ∀ P : Program n, ∀ x : Word, ∃ R : State n → C → Prop,
    R (initial n x) (atHead (code P) x) ∧
    (∀ s c a, R s c → P s.q s.a = some a →
      ∃ k y, Walk c (k+1) y ∧ R (takeStep s a) y) ∧
    (∀ s c, R s c → P s.q s.a = none → ∃ k y, Walk c k y ∧ End y s.log)

theorem loop (h : AfterLoad) : Phases := by
  intro n P x
  obtain ⟨R,r,m,f⟩ := h n P x
  have b := ArticleInitialize.legal (code P) x ⟨n,P,rfl⟩
  exact ⟨R,⟨⟨_,_,b,r⟩,m,f⟩⟩

theorem concrete {a : Code → Word} (ok : ArticleGraph.Works a)
    (p : Primrec a) (after : AfterLoad) :
    Primrec₂ (fun c x => Syntax.code (ArticleReaders.tree machine (a c) x)) ∧
    ArticleMain.Law machine a :=
  ArticleMain.uniform ok p (loop after)
end
end ArticleFinal
#print axioms ArticleFinal.loop
#print axioms ArticleFinal.concrete
