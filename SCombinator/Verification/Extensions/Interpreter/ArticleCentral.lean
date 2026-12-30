import ArticleShort
import ArticleAfter

namespace ArticleCentral
open Bare Relay Fixed50
open ArticlePhysical (machine)
open ArticleReaders (tree)
open Nat.Partrec (Code)
noncomputable section

/-- The compiler is chosen once. The concrete table, constructor and
    observations are the same in all clauses, including the converse. -/
theorem main : ∃ a : Code → Word, ArticleGraph.Works a ∧ Primrec a ∧
    ArticleFinal.AfterLoad ∧
    Primrec₂ (fun c x => Syntax.code (tree machine (a c) x)) ∧ ArticleMain.Law machine a := by
  obtain ⟨a,w,p,g⟩ := ArticleShort.main ArticleAfter.complete
  exact ⟨a,w,p,ArticleAfter.complete,g⟩

end
end ArticleCentral
#print axioms ArticleCentral.main
