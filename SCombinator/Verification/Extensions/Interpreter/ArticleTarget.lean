import ArticleFactor
import ArticleDirect

/- The audited physical file and the very same translated words occur
   in both conjuncts. This equivalence does not assume the existence
   of a base producer or a post-loading invariant. -/
namespace ArticleTarget
open Bare Relay Fixed50 ArticleFactor ArticleAssemble
open ArticlePhysical (machine)
open ArticleReaders (tree)
open Nat.Partrec (Code)
set_option maxHeartbeats 1500000
noncomputable section

def Goal : Prop := ∃ a : Code → Word, ArticleGraph.Works a ∧ Primrec a ∧
    ArticleFinal.AfterLoad ∧
    Primrec₂ (fun c x => Syntax.code (tree machine (a c) x)) ∧ ArticleMain.Law machine a

theorem exactObligations : Goal ↔ One ∧ ArticleFinal.AfterLoad := by
  constructor
  · rintro ⟨a,ok,p,h,_⟩
    exact ⟨oneIff.mpr ⟨a,ok,p⟩,h⟩
  · rintro ⟨⟨n,P,f⟩,h⟩
    obtain ⟨ok,p⟩ := compiler P f
    exact ⟨compile P,ok,p,h,ArticleDirect.concrete ok p h⟩

theorem adapter : Goal ↔ ArticleMain.Adapter ∧ ArticleFinal.AfterLoad := by
  rw [exactObligations,ArticleMain.adapterIff]
  exact and_congr (oneIff.trans upgrade.symm) Iff.rfl

end
end ArticleTarget
#print axioms ArticleTarget.exactObligations
#print axioms ArticleTarget.adapter
