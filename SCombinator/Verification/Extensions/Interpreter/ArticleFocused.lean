import ArticleBridge
import ArticleTarget

/- Section 7 and the three observers. Expose one and the same map from
   codes to legal words before any data or function is given. -/
namespace ArticleFocused
open Bare Relay Fixed50 ArticleNamed ArticleControl ArticleAssemble
open ArticlePhysical (machine)
open ArticleReaders (tree)
open Nat.Partrec (Code)
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
noncomputable section

def translate {n : Nat} (T : Tape.TM n) (q : Fin n) : Code → Word :=
  compile (program (table T q) (start q))

theorem primitive {n : Nat} (T : Tape.TM n) (q : Fin n) : Primrec (translate T q) :=
  compiledPrim _

theorem fixed : ∃ n, ∃ T : Tape.TM n, ∃ q : Fin n,
    WordRoot.SourceLaw q T Index.interpreter ∧
    ArticleGraph.Works (translate T q) ∧ Primrec (translate T q) := by
  obtain ⟨n,T,q,f⟩ := Single.historicalSource
  exact ⟨n,T,q,f,compiler _ (ArticleBridge.base T q f)⟩

theorem remaining : ArticleTarget.Goal ↔ ArticleFinal.AfterLoad := by
  rw [ArticleTarget.exactObligations]
  exact ⟨And.right,fun a => ⟨ArticleBridge.one,a⟩⟩

theorem main (h : ArticleFinal.AfterLoad) : ∃ a : Code → Word,
    ArticleGraph.Works a ∧ Primrec a ∧
    Primrec₂ (fun c x => Syntax.code (tree machine (a c) x)) ∧ ArticleMain.Law machine a := by
  obtain ⟨_,T,q,_,w,p⟩ := fixed
  exact ⟨translate T q,w,p,ArticleDirect.concrete w p h⟩

end
end ArticleFocused
#print axioms ArticleFocused.primitive
#print axioms ArticleFocused.fixed
#print axioms ArticleFocused.remaining
#print axioms ArticleFocused.main
