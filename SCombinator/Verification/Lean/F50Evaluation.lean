import F50Measured

/- The search is fixed before a table or even a source language is
   chosen. The search applies to every pure S seed. Its domain may be empty. -/
namespace Fixed50.Measured
open Bare Relay
open Fixed50.Result (tree)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def trial (a : Tree) (i : Nat) : Option Word := Character.decode (Stream.read a i)
def answer (a : Tree) : Part Word := Nat.rfindOpt (trial a)

theorem trials (a : Tree) (y : Word) :
    (∃ i, trial a i=some y) ↔ Sees a y := by
  simp only [observes,trial,Character.checked]

theorem graph (a : Tree) (y : Word) : y ∈ answer a ↔ Sees a y := by
  constructor
  · intro h
    exact (trials _ _).mp (Nat.rfindOpt_spec h)
  · intro h
    obtain ⟨i,e⟩ := (trials _ _).mpr h
    have d : (Nat.rfindOpt (trial a)).Dom := Nat.rfindOpt_dom.mpr ⟨i,y,e⟩
    have k := Part.get_mem d
    have j := (trials _ _).mp (Nat.rfindOpt_spec k)
    rw [unique h j]
    exact k

theorem partialReader {α : Type} [Primcodable α] (family : α → Tree)
    (enc : Computable (fun x => Syntax.code (family x))) :
    Partrec (fun x => answer (family x)) := by
  apply Character.converse family enc
  intro x y
  exact (graph _ _).trans (observes _ _)

def evaluate (p x : Word) := answer (tree p x)

theorem raw : Partrec (fun w => answer (Physical.seed w)) :=
  partialReader Physical.seed Physical.encoder.to_comp

theorem fileRec (p : Word) : Partrec (evaluate p) :=
  partialReader (tree p) (Result.prim p).to_comp

theorem sectionGraph (p : Word) (f : Word →. Word) :
    (∀ x y, y ∈ f x ↔ Sees (tree p x) y) ↔ f=evaluate p := by
  constructor
  · intro h
    exact funext (fun x => Part.ext (fun y => (h x y).trans (graph _ _).symm))
  · rintro rfl x y
    exact graph _ _

theorem criterion (f : Word →. Word) :
    Partrec f ↔ ∃ p, f=evaluate p := by
  constructor
  · intro h
    obtain ⟨p,g⟩ := (Main.parityOnly f).mp h
    exact ⟨p,(sectionGraph p f).mp (fun x y => (g x y).trans (observes _ _).symm)⟩
  · rintro ⟨p,rfl⟩
    exact fileRec p

theorem actual (f : Word →. Word) :
    Partrec f ↔ ∃ p, ∀ x y, y ∈ f x ↔
      ∃ b t, Record (tree p x) b t ∧ Observable.run Observable.initial b=Character.output y := by
  change Partrec f ↔ ∃ p, ∀ x y, y ∈ f x ↔ Sees (tree p x) y
  rw [criterion]
  exact exists_congr (fun p => (sectionGraph p f).symm)

end

#print axioms Fixed50.Measured.trials
#print axioms Fixed50.Measured.graph
#print axioms Fixed50.Measured.partialReader
#print axioms Fixed50.Measured.raw
#print axioms Fixed50.Measured.fileRec
#print axioms Fixed50.Measured.sectionGraph
#print axioms Fixed50.Measured.criterion
#print axioms Fixed50.Measured.actual
end Fixed50.Measured
