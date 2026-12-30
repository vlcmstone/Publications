import F50Main
import F50Waves
import F50Constants

/- The universal quantifier over reducts and the one over inputs
   are both inside the same witness of the source program. -/
namespace Fixed50.Unified
open Bare Relay Free Physical
open Relay.Early (Patch)
open Relay.Interleaved (Across)
open Fixed50.Journal (Agree)
open Fixed50.View (V W Includes target)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

structure Observed {n : Nat} (q : Fin n) (M : ROM.Machine n) (z : Word) (x : Tree) : Prop where
  memory : Recall.readRaw x=some (file q M,z)
  dimension : (Recall.readRaw x).map (fun p => Numbering.records p.1 / 4) = some n
  contains : Includes (V n x) (W n x)
  direct : Includes (V n x) (target q M z)
  promoted : Includes (W n x) (target q M z)
  persists : ∀ y, Path x y → Includes (V n x) (V n y) ∧ Includes (W n x) (W n y)
  material : ∃ t, Patch x t ∧ Path x t ∧ W n x=V n t ∧ W n t=W n x ∧
    (∀ y, Patch x y → y=t) ∧
    (∃ k, ∀ m ≥ k, ∀ s, View.poll n m x s=some (W n x s))
  extension : ∀ m : Nat, ∃ t, Path x t ∧ ∀ y, Path t y →
    ∀ s : Word, s.length≤m → Agree q M z y s

structure Bundle {n : Nat} (q : Fin n) (M : ROM.Machine n) (z : Word) : Prop where
  live : Fibre.Live (atInput q M z)
  read : ∀ x, Path (atInput q M z) x → Observed q M z x
  uniform : ∀ m : Nat, ∃ k, ∀ j ≥ k, ∀ x y, Path (atInput q M z) x → Across j x y →
    ∀ s : Word, s.length≤m → Agree q M z y s
  fair : ∀ g : Nat → Tree, Deadline.LocalFair g → Path (atInput q M z) (g 0) →
    ∀ m : Nat, ∃ k, ∀ j ≥ k, ∀ s : Word, s.length≤m → Agree q M z (g j) s
  obstruction : ∀ i : Bool, View.target q M z [i] =
      some (Numbering.label q (Report.action M i (Contract.input q z))) ∧
    ¬ InnerAudit.Covers (V n) (atInput q M z) [i] ∧ ¬ InnerAudit.Covers (W n) (atInput q M z) [i]

theorem observe {n : Nat} {q : Fin n} {M : ROM.Machine n} {z : Word} {x : Tree}
    (h : Path (atInput q M z) x) : Observed q M z x := by
  have law := Screen.renamed q M z
  exact ⟨Recall.recover h,View.dimension h,Journal.contains law h,
    fun _ _ e => (Journal.direct law h (.nil _) e).1,
    fun _ _ e => (Journal.promoted law h (.nil _) e).1,
    fun _ r => ⟨Journal.retained law h r,fun _ _ e => (Journal.promoted law h r e).2⟩,
    Sites.canonical (Screen.localLaw q M z) h,fun m => Journal.together law m id h⟩

theorem everyTable {n : Nat} (q : Fin n) (M : ROM.Machine n) (z : Word) :
    Bundle q M z :=
  ⟨Screen.active q M z,fun _ h => observe h,Waves.depth q M z,
   fun _ f h m => Waves.eventual m f h,InnerProof.child q M z⟩

def Statement (f : Word →. Word) : Prop :=
  ∃ (n : Nat) (T : Tape.TM n) (q : Fin n),
    let M := Blocks.twin T
    let p := file q M
    Main.same p f ∧ ∀ x : Word,
      let w := channel p (Standard.input x)
      Result.tree p x=outer (w.foldr bit Z) ∧
      SizeH.nodes (Result.tree p x)=1315029+648*w.length ∧
      height (Result.tree p x)=4317+30*w.length ∧
      Bundle q M (Standard.input x)

theorem criterion (f : Word →. Word) : Partrec f ↔ Statement f := by
  constructor
  · intro h
    obtain ⟨n,T,q,s⟩ := Main.forward h
    refine ⟨n,T,q,s,?_⟩
    intro x
    let w := channel (file q (Blocks.twin T)) (Standard.input x)
    exact ⟨Physical.fold w,(measures w).1,(measures w).2,everyTable q _ _⟩
  · rintro ⟨n,T,q,s,_⟩
    exact (Main.criterion f).mpr ⟨n,T,q,s⟩

end

#print axioms Fixed50.Unified.observe
#print axioms Fixed50.Unified.everyTable
#print axioms Fixed50.Unified.criterion
end Fixed50.Unified
