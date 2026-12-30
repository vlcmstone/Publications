import F50Whole
import F50TimeScale
import F50Single

/- Choose the table from the source law. The decoded graph alone would
   not justify replacing the literal output in a cost estimate. -/
namespace Fixed50.Accounted
open Bare Relay Physical
open Nat.Partrec (Code)
open Fixed50.Index (interpreter applyCode frame encodeAt)
open Fixed50.Result (tree)
open Fixed50.WordRoot (Program)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12288

variable {n : Nat} {q : Fin n} {T : Tape.TM n} {c : Code}
  {f : Word →. Word} {x : Word}

structure Run (q : Fin n) (T : Tape.TM n) (c : Code) (f : Word →. Word) (x : Word) : Prop where
  indexed : Conclusion.Indexed q T c f x
  readers : Single.Facts (tree (file q (Blocks.twin T)) (frame c x)) (f x)
  clock : TimeScale.AtInput q T (frame c x) (f x)

theorem same (s : Program q T interpreter) (w : Word) :
    Candidate.SameSeed q T interpreter w :=
  ⟨Candidate.compiled q T w,Source.programLength q T,Physical.fold _,
   Observable.physicalSize _ _,s.load w,s.decoded w,
   Unified.everyTable q (Blocks.twin T) (Standard.input w)⟩

theorem atCode (s : Program q T interpreter)
    (e : interpreter (frame c x) = f x) : Run q T c f x := by
  refine ⟨Conclusion.indexed (same s) (Index.rebase (s.decoded _) e),?_,?_⟩
  · rw [← e]
    exact Single.run s _
  · rw [← e]
    exact TimeScale.input s _

theorem fixed :
    ∃ (n : Nat) (T : Tape.TM n) (q : Fin n) (d u : Code),
      let p := file q (Blocks.twin T)
      Program q T interpreter ∧ Primrec₂ (encodeAt p) ∧
      Transport.Interface p d ∧ Exchange.Bidirectional p u ∧
      (∀ c x, Index.number (frame c x)=c ∧ Index.rest (frame c x)=x ∧
        Run q T c (applyCode c) x) ∧
      ∀ f : Word →. Word, Partrec f ↔ ∃ c : Code, ∀ x, Run q T c f x := by
  obtain ⟨n,T,q,s⟩ := WordRoot.compile Index.interpreterRec
  let p := file q (Blocks.twin T)
  have codes : Index.AllCodes p := fun c x =>
    Index.rebase (s.decoded (frame c x)) (Index.evalAt c x)
  obtain ⟨d,a⟩ := Index.indexOf Description.computable
  obtain ⟨u,b⟩ := Exchange.back
  refine ⟨n,T,q,d,u,s,Index.joint p,Transport.assemble ⟨codes,a⟩,
    Exchange.assemble codes b,?_,?_⟩
  · intro c x
    exact ⟨(Index.recover c x).1,(Index.recover c x).2,atCode s (Index.evalAt c x)⟩
  intro f
  constructor
  · intro h
    obtain ⟨c,e⟩ := (Index.allPrograms f).mp h
    exact ⟨c,fun x => atCode s (e x)⟩
  · rintro ⟨c,h⟩
    exact (Index.indexedFunction codes f).mpr ⟨c,fun x => (h x).indexed.computes⟩

end
#print axioms Fixed50.Accounted.same
#print axioms Fixed50.Accounted.atCode
#print axioms Fixed50.Accounted.fixed
end Fixed50.Accounted
