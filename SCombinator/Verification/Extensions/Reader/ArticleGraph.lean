import ArticleSyntax
import ArticleReaders
import ArticleDispatch

/- The all-producers statement and the quantifiers for the functional
   specialization. Choice gives a semantic graph. Its computability
   below follows from a measured search, not from choice. -/
namespace ArticleGraph
open Bare Relay Fixed50 ArticleProducer ArticlePhysical
open Fixed50.Single (Raw Realizes Wraps)
open ArticleReaders (tree)
open Nat.Partrec (Code)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def result (v : Word) : Word →. Word :=
  fun x => ⟨∃ y, Halts v x y, fun h => Classical.choose h⟩

theorem graph (v x y : Word) : y ∈ result v x ↔ Halts v x y := by
  rw [result,Part.mem_mk_iff]
  constructor
  · rintro ⟨h,rfl⟩
    exact h.choose_spec
  · intro a
    have d : ∃ w, Halts v x w := ⟨y,a⟩
    exact ⟨d,ArticleSyntax.output d.choose_spec a⟩

def Works (a : Code → Word) :=
  ∀ c, Legal (a c) ∧ ∀ x y, Halts (a c) x y ↔ y ∈ Index.applyCode c x

theorem wrapsIff {n : Nat} {q : Fin n} {T : Tape.TM n}
    (law : WordRoot.SourceLaw q T Index.interpreter) (a : Code → Word) :
    (Wraps q T Halts a ∧ ∀ c, Legal (a c)) ↔ Works a := by
  have eq (c : Code) (x y : Word) : LogProof.Result T
      (Contract.input q (Standard.input (Index.frame c x))) (LinearBridge.literal y) ↔
      y ∈ Index.applyCode c x := by
    rw [law,Index.evalAt]
    constructor
    · rintro ⟨z,h,e⟩
      exact (Single.injectLiteral e).symm ▸ h
    · exact fun h => ⟨y,h,rfl⟩
  exact ⟨fun h c => ⟨h.2 c,fun x y => (h.1 c x y).trans (eq c x y)⟩,
    fun h => ⟨fun c x y => ((h c).2 x y).trans (eq c x y).symm,fun c => (h c).1⟩⟩

variable {T : Tape.TM 828} {v : Word}

theorem graphRule (sim : Realizes T Halts Legal) (ok : Legal v) (x w : Word) :
    Raw T v x w ↔ Parity.encoded (result v) x w := by
  rw [sim v ok]
  exact exists_congr fun y => and_congr (graph v x y).symm Iff.rfl

theorem universalAgreement (sim : Realizes T Halts Legal) (ok : Legal v) :
    Partrec (result v) ∧
    (∀ x, AnswersAt (tree T v x) (result v) x) ∧
    (∀ x, SameAnswer.MatchAt (tree T v x) (result v x)) ∧
    ∀ d : Compact.Device, Compact.Chosen d → ∀ x y,
      Halts v x y ↔ Compact.Reports d (tree T v x) y := by
  have h := graphRule sim ok
  have e (x : Word) := ArticleReaders.answers T (f:=result v) (x:=x) (v:=v) (h x)
  have m (x : Word) := ArticleReaders.three T (f:=result v) (x:=x) (v:=v) (h x)
  exact ⟨ArticleReaders.reverse T v _ (fun x => (e x).1),e,m,
    fun _ s x y => (graph v x y).symm.trans (Compact.reads (m x) s)⟩

theorem allFiles (h : ArticleDispatch.Phases) (ok : Legal v) :
    Partrec (result v) ∧ ∀ x, SameAnswer.MatchAt (tree machine v x) (result v x) := by
  have g := universalAgreement (ArticleDispatch.realization h) ok
  exact ⟨g.1,g.2.2.1⟩

theorem producerGraph (h : ArticleDispatch.Phases) {a : Code → Word} (adapter : Works a)
    (d : Compact.Device) (s : Compact.Chosen d) (f : Word →. Word) :
    Partrec f ↔ ∃ v, Legal v ∧ ∀ x y, y ∈ f x ↔ Compact.Reports d (tree machine v x) y := by
  have sim := ArticleDispatch.realization h
  constructor
  · intro u
    obtain ⟨c,r⟩ := Index.indexOf u
    have e := adapter c
    refine ⟨a c,e.1,fun x y => ?_⟩
    rw [← Index.resultOf r x]
    exact (e.2 x y).symm.trans ((universalAgreement sim e.1).2.2.2 d s x y)
  · rintro ⟨v,ok,eq⟩
    have g := universalAgreement sim ok
    exact g.1.of_eq fun x => Part.ext fun y =>
      (graph v x y).trans ((g.2.2.2 d s x y).trans (eq x y).symm)

theorem effective {a : Code → Word} (p : Primrec a) :
    Primrec₂ (fun c x => Syntax.code (tree machine (a c) x)) :=
  ((ArticleReaders.encoding machine).comp (p.comp Primrec.fst) Primrec.snd).to₂
end
end ArticleGraph
#print axioms ArticleGraph.graph
#print axioms ArticleGraph.wrapsIff
#print axioms ArticleGraph.universalAgreement
#print axioms ArticleGraph.allFiles
#print axioms ArticleGraph.producerGraph
#print axioms ArticleGraph.effective
