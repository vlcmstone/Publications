import F50Finalizer
import F50CellAnswer
import F50Measured

/- A converse using actual H records, even for an arbitrary pure seed
   with a finite head orbit. No dummy tree, observer on trees, tape
   well-formedness, or table validity in the converse. -/
namespace Fixed50.TotalReader
open Bare Relay
open Fixed50.Measured (Record exactRecord upto)
open Fixed50.Result (tree)
open Fixed50.Finalizer (raw)
open Fixed50.CellStream (run initial decode)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

def accepts (a : Tree) (y : Word) : Prop :=
  ∃ b t, Record a b t ∧ run initial b=Character.output y

def tryAt (s : Word) (n : Nat) : Option Word :=
  (Character.decode (raw 1 (Observe.bits s n))).map Standard.out

theorem primitive : Primrec₂ tryAt := by
  have p : Primrec (raw 1) := Signal.payPrim.comp (Signal.mealy Product.small 1)
  exact (Primrec.option_map₁ Standard.outPrim).comp₂
    ((Character.decodePrim.comp p).comp₂ Observe.bitsPrim)

theorem physical (a : Tree) (n : Nat) :
    tryAt (Syntax.code a) n=decode (Witness.sample a n) := by
  rw [tryAt,Observe.bitsCode,(Finalizer.both _).1]

theorem found (a : Tree) (y : Word) :
    accepts a y ↔ ∃ n, tryAt (Syntax.code a) n=some y := by
  constructor
  · rintro ⟨b,t,h,d⟩
    refine ⟨b.length,?_⟩
    rw [physical,(exactRecord h).2,CellStream.decode,Character.checked]
    exact d
  · rintro ⟨n,d⟩
    obtain ⟨t,h⟩ := upto a n
    rw [physical,CellStream.decode,Character.checked] at d
    exact ⟨_,t,h,d⟩

theorem fixed {a : Tree} {i j : Nat} {y : Word} (l : i≤j)
    (e : tryAt (Syntax.code a) i=some y) : tryAt (Syntax.code a) j=some y := by
  have p := List.take_prefix i (Witness.sample a j)
  rw [Witness.cut,Nat.min_eq_right l] at p
  obtain ⟨r,d⟩ := p
  rw [physical] at e ⊢
  have h : 3 ∈ raw 1 (Witness.sample a i) := by
    by_contra v
    rw [(Finalizer.both _).1,Finalizer.unsealed v] at e
    cases e
  rw [← d,CellStream.decode,(Finalizer.stable _ h r).2]
  exact e

def answer (a : Tree) := Nat.rfindOpt (tryAt (Syntax.code a))

theorem graph (a : Tree) (y : Word) : y ∈ answer a ↔ accepts a y := by
  rw [found]
  exact Nat.rfindOpt_mono (f:=tryAt (Syntax.code a))
    (fun {_ _ _} l e => fixed (a:=a) l e)

theorem partialReader {α : Type} [Primcodable α] (family : α → Tree)
    (enc : Computable (fun x => Syntax.code (family x))) :
    Partrec (fun x => answer (family x)) := by
  exact Partrec.rfindOpt (primitive.to_comp.comp (enc.comp Computable.fst) Computable.snd).to₂

theorem active (a : Tree) (h : Main.PhysicalLaw a) (y : Word) :
    accepts a y ↔ CellStream.Sees a y := by
  simp only [found,physical,Observable.parities h,CellStream.decode,Character.checked,
    CellStream.Sees]

theorem complete (f : Word →. Word) :
    Partrec f ↔ ∃ (p : Word), ∀ x y, y ∈ f x ↔
      ∃ b t, Record (tree p x) b t ∧ run initial b=Character.output y := by
  constructor
  · intro h
    obtain ⟨n,M,q,u⟩ := (CellStream.universal f).mp h
    refine ⟨file q M,fun x y => ?_⟩
    have d := Main.physical (Result.tape q M (Standard.input x) (fun _ => Iff.rfl))
    exact (u x y).trans (active _ d y).symm
  · rintro ⟨p,h⟩
    have e : f=(fun x => answer (tree p x)) :=
      funext (fun x => Part.ext (fun y => (h x y).trans (graph _ _).symm))
    rw [e]
    exact partialReader (tree p) (Result.prim p).to_comp

end

#print axioms Fixed50.TotalReader.primitive
#print axioms Fixed50.TotalReader.physical
#print axioms Fixed50.TotalReader.found
#print axioms Fixed50.TotalReader.fixed
#print axioms Fixed50.TotalReader.graph
#print axioms Fixed50.TotalReader.partialReader
#print axioms Fixed50.TotalReader.active
#print axioms Fixed50.TotalReader.complete
end Fixed50.TotalReader
