import ArticleFocused

/- Use the binary source theorem directly. This avoids passing through
   the proof about a different physical term just to retrieve a source
   machine. No change of the 828-state file, frames, or readers. -/
namespace ArticleShort
open Bare Relay Fixed50 ArticleNamed ArticleControl ArticleAssemble
open ArticlePhysical (machine)
open ArticleReaders (tree)
open ArticleFocused (translate)
open Nat.Partrec (Code)
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
noncomputable section

theorem source {f : Word →. Word} (h : Partrec f) :
    ∃ n, ∃ T : Tape.TM n, ∃ q : Fin n, WordRoot.SourceLaw q T f := by
  obtain ⟨n,q,M,g⟩ := LinearBridge.linearPost h
  refine ⟨n+n,PostBridge.compile M,PostBridge.base q,?_⟩
  intro x w
  exact (Input.bridge M q (LinearBridge.literal x) w).symm.trans (g x w)

theorem effective : ∃ a : Code → Word, ArticleGraph.Works a ∧ Primrec a := by
  obtain ⟨_,T,q,g⟩ := source Index.interpreterRec
  exact ⟨translate T q,compiler _ (ArticleBridge.base T q g)⟩

theorem main (h : ArticleFinal.AfterLoad) : ∃ a : Code → Word,
    ArticleGraph.Works a ∧ Primrec a ∧
    Primrec₂ (fun c x => Syntax.code (tree machine (a c) x)) ∧ ArticleMain.Law machine a := by
  obtain ⟨a,w,p⟩ := effective
  exact ⟨a,w,p,ArticleDirect.concrete w p h⟩

theorem equivalent : ArticleTarget.Goal ↔ ArticleFinal.AfterLoad := by
  constructor
  · exact fun ⟨_,_,_,h,_⟩ => h
  · intro h
    obtain ⟨a,w,p,g⟩ := main h
    exact ⟨a,w,p,h,g⟩

end
end ArticleShort
#print axioms ArticleShort.source
#print axioms ArticleShort.effective
#print axioms ArticleShort.main
#print axioms ArticleShort.equivalent
