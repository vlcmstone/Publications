import ArticleDirect
import ArticleAfter

/- The same compiled tree serves every completed reading. No program index
   or effectiveness witness for the producer is an input to this statement.
   The progressive window before commitment is a separate observation. -/
namespace ArticleAgreement
open Bare Relay Fixed50
open ArticleProducer (Legal Halts)
open ArticleReaders (tree)
open ArticlePhysical (machine)
open ArticleGraph (result)

theorem completed {v : Word} (ok : Legal v) :
    Partrec (result v) ∧
    (∀ x, AnswersAt (tree machine v x) (result v) x) ∧
    (∀ x, SameAnswer.MatchAt (tree machine v x) (result v x)) ∧
    ∀ d : Compact.Device, Compact.Chosen d → ∀ x y,
      Halts v x y ↔ Compact.Reports d (tree machine v x) y := by
  have raw := ArticleGraph.graphRule (ArticleCore.implemented ArticleAfter.complete) ok
  have readings (x : Word) :=
    ArticleDirect.readers (T := machine) (v := v) (x := x) (f := result v) (raw x)
  have both (x : Word) := (readings x).2
  have answers (x : Word) : AnswersAt (tree machine v x) (result v) x :=
    ⟨(readings x).1,fun _ _ z _ k _ => Compact.point (both x) k z,
      fun _ h => Compact.date (both x) h⟩
  refine ⟨ArticleReaders.reverse machine v _ (fun x => (answers x).1), answers, both, ?_⟩
  intro d hd x y
  exact (ArticleGraph.graph v x y).symm.trans (Compact.reads (both x) hd)
end ArticleAgreement

#print axioms ArticleAgreement.completed

