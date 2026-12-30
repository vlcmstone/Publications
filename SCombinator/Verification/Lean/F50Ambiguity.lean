import F50Loose
import F50Cursor
import F50Frames
import F50WordRoot
import RelayEcho

/- Same phenomenon on the standard domain of the functional theorem.
   The 13-bit encoding is monotone in the only variable bit of each cell.
   A correct observer uses the actual journal and never chooses a logical
   history as a substitute for that journal. -/
namespace Fixed50.Ambiguity
open Bare Relay
open LinearBridge (literal)
open Fixed50.Loose (Raises done table)
open Fixed50.Result (tree)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

variable {x y u v : Word}

theorem append (a : Raises x y) (b : Raises u v) : Raises (x++u) (y++v) := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h ih

theorem same (x : Word) : Raises x x := by
  induction x with
  | nil => exact .nil
  | cons b x ih => exact .cons id ih

theorem cells (h : Raises x y) :
    Raises (x.flatMap Observable.block) (y.flatMap Observable.block) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact append (.cons id (.cons id (.cons id (.cons h (same (List.replicate 9 false)))))) ih

theorem liftCells (h : Raises x y) : Raises (literal x) (literal y) := by
  rw [← Observable.frameEq,← Observable.frameEq]
  exact append (same Observable.header) (cells h)

theorem nonempty (x : Word) : literal x ≠ [] := by
  rw [← Observable.frameEq]
  intro e
  cases e

theorem program : WordRoot.Program 0 Examples.retired Echo.identity :=
  WordRoot.lift Echo.halt

def ReadsOnly (a : Tree) (x : Word) : Prop :=
  (∀ w, (∃ t, Free.Path a t ∧ Observable.read t=some w) ↔ w=x) ∧
  (∀ w, (∃ i t, orbit a i=some t ∧ LeftmostH.iter a i=some t ∧
      Observable.read t=some w) ↔ w=x) ∧
  (∀ w, (∃ i, Observable.run Observable.initial (Observable.bits a i) =
      Character.output w) ↔ w=x) ∧ Measured.answer a=Part.some x

theorem observed (x : Word) : ReadsOnly (tree table x) x := by
  have c := program.decoded x
  exact ⟨fun w => (c.unrestricted w).symm.trans Part.mem_some_iff,
    fun w => (c.decoded w).symm.trans Part.mem_some_iff,
    fun w => (c.finiteState w).symm.trans Part.mem_some_iff,program.measured x⟩

/-- At the one physical cursor, the unjournaled relation holds for
    every raised literal. The visible output remains exactly x. -/
theorem standard (x : Word) :
    ReadsOnly (tree table x) x ∧
    ∃ k y z l, Beacon.Trace k (tree table x)
        (Price.wrapped (channel table (Standard.input x)) y) ∧
      y = Safety.cursor rows z l ∧ Beacon.Notes l (literal x) ∧
      Trial.Memory (done (literal x)) z ∧
      ∀ w, Raises x w → Trial.Memory (done (literal w)) z := by
  obtain ⟨k,y,t,z,l,g,h,m,u⟩ := Loose.real (literal x) (nonempty x)
  exact ⟨observed x,k,y,z,l,t,g,h,m,fun _ e => u _ (liftCells e)⟩

theorem allWords (n : Nat) :
    let x := List.replicate n false
    ReadsOnly (tree table x) x ∧
    ∃ k y z l, Beacon.Trace k (tree table x)
        (Price.wrapped (channel table (Standard.input x)) y) ∧
      y = Safety.cursor rows z l ∧ Beacon.Notes l (literal x) ∧
      ∀ w : Word, w.length = n → Trial.Memory (done (literal w)) z := by
  obtain ⟨a,k,y,z,l,t,e,h,_,u⟩ := standard (List.replicate n false)
  refine ⟨a,k,y,z,l,t,e,h,fun w f => u w ?_⟩
  rw [← f]
  exact Loose.bottom w

/-- Even allowing the decoder to know the decoded length (one), a claim
    quantified over all Memory witnesses is false. No impossibility is
    claimed for a decoder on a smaller class of prioritized witnesses. -/
theorem impossible :
    ¬ ∃ d : Tree → Word, ∀ z (w : Word), w.length = 1 →
      Trial.Memory (done (literal w)) z → d z = w := by
  rintro ⟨d,h⟩
  obtain ⟨_,_,_,z,_,_,_,_,g⟩ := allWords 1
  have p := h z [false] rfl (g [false] rfl)
  have q := h z [true] rfl (g [true] rfl)
  cases p.symm.trans q

theorem journal {l : List Tree} (p : Beacon.Notes l (literal x))
    (q : Beacon.Notes l (literal y)) : x=y := by
  have e := (Lock.stable p.1 (Free.same _)).symm.trans (Lock.stable q.1 (Free.same _))
  exact (Standard.recoverWord x).symm.trans
    ((congrArg Standard.out e).trans (Standard.recoverWord y))

end

#print axioms Fixed50.Ambiguity.append
#print axioms Fixed50.Ambiguity.same
#print axioms Fixed50.Ambiguity.cells
#print axioms Fixed50.Ambiguity.liftCells
#print axioms Fixed50.Ambiguity.nonempty
#print axioms Fixed50.Ambiguity.program
#print axioms Fixed50.Ambiguity.observed
#print axioms Fixed50.Ambiguity.standard
#print axioms Fixed50.Ambiguity.allWords
#print axioms Fixed50.Ambiguity.impossible
#print axioms Fixed50.Ambiguity.journal
end Fixed50.Ambiguity
