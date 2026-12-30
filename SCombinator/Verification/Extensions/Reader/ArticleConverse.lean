import ArticleGraph

/- Each compact parity reader has its own effective search on actual
   H records. No transfer from the other reader is made here. -/
namespace ArticleConverse
open Bare Relay Fixed50 ArticleReaders
open ArticlePhysical (machine)
open ExactDecoders (early complete)
set_option maxHeartbeats 1300000
noncomputable section

theorem earlyGraph (a : Tree) (y : Word) :
    Compact.Reports early a y ↔ Measured.Sees a y := by
  simp only [Compact.Reports,Measured.Sees,ExactDecoders.early,FastPhase.reference]

theorem completeGraph (a : Tree) (y : Word) :
    Compact.Reports complete a y ↔ TotalReader.accepts a y := by
  simp only [Compact.Reports,TotalReader.accepts,ExactDecoders.complete,CellAdapter.reference]

theorem family {α : Type} [Primcodable α] (a : α → Tree)
    (enc : Computable (fun i => Syntax.code (a i)))
    (d : Compact.Device) (pick : Compact.Chosen d)
    (f : α →. Word) (h : ∀ i y, y ∈ f i ↔ Compact.Reports d (a i) y) :
    Partrec f := by
  rcases pick with rfl|rfl
  · exact (Measured.partialReader a enc).of_eq fun i => Part.ext fun y =>
      (Measured.graph (a i) y).trans ((earlyGraph (a i) y).symm.trans (h i y).symm)
  · exact (TotalReader.partialReader a enc).of_eq fun i => Part.ext fun y =>
      (TotalReader.graph (a i) y).trans ((completeGraph (a i) y).symm.trans (h i y).symm)

theorem anyFile (T : Tape.TM 828) (v : Word)
    (d : Compact.Device) (pick : Compact.Chosen d)
    (f : Word →. Word) (h : ∀ x y, y ∈ f x ↔ Compact.Reports d (tree T v x) y) :
    Partrec f :=
  family (tree T v) (((encoding T).comp (.const v) Primrec.id).to_comp) d pick f h

def Forwards (T : Tape.TM 828) (d : Compact.Device) : Prop :=
  ∀ c, ∃ v, ArticleProducer.Legal v ∧
    ∀ x y, y ∈ Index.applyCode c x ↔ Compact.Reports d (tree T v x) y

theorem reduce (T : Tape.TM 828) (d : Compact.Device) (pick : Compact.Chosen d)
    (ok : Forwards T d) (f : Word →. Word) :
    Partrec f ↔ ∃ v, ∀ x y, y ∈ f x ↔ Compact.Reports d (tree T v x) y := by
  constructor
  · intro p
    obtain ⟨c,u⟩ := Index.indexOf p
    obtain ⟨v,_,r⟩ := ok c
    exact ⟨v,fun x y => by rw [← Index.resultOf u x]; exact r x y⟩
  · rintro ⟨v,h⟩
    exact anyFile T v d pick f h

theorem actual (d : Compact.Device) (pick : Compact.Chosen d)
    (f : Word →. Word)
    (h : ∃ v, ∀ x y, y ∈ f x ↔ Compact.Reports d (tree machine v x) y) :
    Partrec f := by
  obtain ⟨v,r⟩ := h
  exact anyFile machine v d pick f r
end
end ArticleConverse
#print axioms ArticleConverse.earlyGraph
#print axioms ArticleConverse.completeGraph
#print axioms ArticleConverse.family
#print axioms ArticleConverse.anyFile
#print axioms ArticleConverse.reduce
#print axioms ArticleConverse.actual
