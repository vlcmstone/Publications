import ArticleLength
import ArticleGraph
import ArticleWindow
import ArticleReaders
import ArticleDispatch
import ArticleBoot
import ArticleClosing
import ArticleCuts

/- Index, program and data are separate. No abstract machine can be
   substituted for the concrete 828-state table in this statement. -/
namespace ArticleMain
open Bare Relay Fixed50 Fixed50.Physical
open Nat.Partrec (Code)
open ArticleProducer (Legal Halts)
open ArticlePhysical (machine)
open ArticleReaders (tree)
open Fixed50.Single (Raw Realizes Wraps)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem geometry (v x : Word) :
    SizeH.nodes (tree machine v x) = 87619557 + 33696*v.length + 16848*x.length ∧
    height (tree machine v x) = 3999897 + 1560*v.length + 780*x.length :=
  ArticlePhysical.seedSize v x

theorem constructor : Primrec₂ (fun v x => Syntax.code (tree machine v x)) :=
  ArticleReaders.encoding machine

theorem preambleExact (v x : Word) :
    let k := ArticleReaders.p machine
    Quiet (start k (Single.z v x)) (preamble k) (scan k (Single.z v x)) ∧
    (preamble k).length = 133106 ∧ keep (preamble k) = [50] ∧ 8 ∉ preamble k :=
  ArticleReaders.load machine v x ArticlePhysical.physicalFile

theorem converse (v : Word) (f : Word →. Word)
    (h : ∀ x y, y ∈ f x ↔ Measured.Sees (tree machine v x) y) : Partrec f :=
  ArticleReaders.reverseGraph machine v f h

def Adapter : Prop :=
  ∀ n, ∀ q : Fin n, ∀ A : Tape.TM n, WordRoot.SourceLaw q A Index.interpreter →
    ∃ compile : Code → Word, Wraps q A Halts compile ∧ ∀ c, Legal (compile c)

def Law (T : Tape.TM 828) (compile : Code → Word) : Prop :=
  (∀ c, Legal (compile c)) ∧
  (∀ c x w, Raw T (compile c) x w ↔ Parity.encoded (Index.applyCode c) x w) ∧
  (∀ f : Word →. Word, Partrec f ↔ ∃ c, ∀ x,
    AnswersAt (tree T (compile c) x) f x) ∧
  ∀ d : Compact.Device, Compact.Chosen d → ∀ f : Word →. Word, Partrec f ↔
    ∃ c, ∀ x y, y ∈ f x ↔ Compact.Reports d (tree T (compile c) x) y

theorem adapterIff : Adapter ↔ ∃ a, ArticleGraph.Works a := by
  constructor
  · intro h
    obtain ⟨n,T,q,u⟩ := Single.historicalSource
    obtain ⟨a,r⟩ := h n q T u
    exact ⟨a,(ArticleGraph.wrapsIff u a).mp r⟩
  · rintro ⟨a,r⟩ _ _ _ u
    exact ⟨a,(ArticleGraph.wrapsIff u a).mpr r⟩

theorem specialize (T : Tape.TM 828) (compile : Code → Word)
    (works : ArticleGraph.Works compile) (sim : Realizes T Halts Legal) :
    Law T compile := by
  obtain ⟨_,_,_,h⟩ := Single.historicalSource
  obtain ⟨wrap,valid⟩ := (ArticleGraph.wrapsIff h compile).mpr works
  have raw := Single.compose h wrap valid sim
  have index (c : Code) (x : Word) :=
    ArticleReaders.three T (f:=Index.applyCode c) (x:=x) (v:=compile c) (raw c x)
  refine ⟨valid,raw,?_,?_⟩
  · intro f
    constructor
    · intro u
      obtain ⟨c,r⟩ := Index.indexOf u
      refine ⟨c,fun x => ArticleReaders.answers T ?_⟩
      intro w
      have e := raw c x w
      unfold Parity.encoded at e ⊢
      rw [Index.resultOf r x] at e
      exact e
    · rintro ⟨c,g⟩
      exact ArticleReaders.reverse T (compile c) f (fun x => (g x).1)
  · intro d s f
    constructor
    · intro u
      obtain ⟨c,r⟩ := Index.indexOf u
      refine ⟨c,fun x y => ?_⟩
      rw [← Index.resultOf r x]
      exact Compact.reads (index c x) s
    · rintro ⟨c,g⟩
      exact ArticleReaders.reverseGraph T (compile c) f
        (fun x y => (g x y).trans (Compact.same (index c x) s))

theorem conditional (adapter : Adapter) (phases : ArticleDispatch.Phases) :
    ∃ compile, Law machine compile :=
  by
    obtain ⟨a,w⟩ := adapterIff.mp adapter
    exact ⟨a,specialize machine a w (ArticleDispatch.realization phases)⟩

theorem uniform {a : Code → Word} (ok : ArticleGraph.Works a)
    (p : Primrec a) (phases : ArticleDispatch.Phases) :
    Primrec₂ (fun c x => Syntax.code (tree machine (a c) x)) ∧ Law machine a :=
  ⟨ArticleGraph.effective p,specialize machine a ok (ArticleDispatch.realization phases)⟩

end
end ArticleMain
#print axioms ArticleMain.geometry
#print axioms ArticleMain.constructor
#print axioms ArticleMain.preambleExact
#print axioms ArticleMain.converse
#print axioms ArticleMain.adapterIff
#print axioms ArticleMain.specialize
#print axioms ArticleMain.conditional
#print axioms ArticleMain.uniform
