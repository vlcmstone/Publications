import F50GuardedLayer
import F50Link

/- Same conclusion as Single.terminal. The only open terms in this
   export are the initial questions and the family of 47 paid actions.
   CutClosed applies the two proofs to this implication. -/
namespace Fixed50.Guarded
open Bare Relay Physical
open Nat.Partrec (Code)
open Fixed50.Index (interpreter applyCode frame)
open Fixed50.Result (tree)
open Fixed50.WordRoot (SourceLaw Program)
open Fixed50.Single (Facts)
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

theorem column (law : Simulation.Laws) {n : Nat} {T : Tape.TM n} {q : Fin n}
    {f : Word →. Word} (h : SourceLaw q T f) : Column q T f := by
  intro x
  exact ⟨Result.tapeOfLaws law q (Blocks.twin T) (Standard.input x) (h x),
    Coverage.tape law T q (Standard.input x) (h x)⟩

theorem choose (law : Simulation.Laws) :
    ∃ (n : Nat) (T : Tape.TM n) (q : Fin n),
      Program q T interpreter ∧ ∀ x,
        Facts (tree (file q (Blocks.twin T)) x) (interpreter x) := by
  obtain ⟨n,q,M,g⟩ := LinearBridge.linearPost Index.interpreterRec
  have h : SourceLaw (PostBridge.base q) (PostBridge.compile M) interpreter := by
    intro x w
    exact (Input.bridge M q (LinearBridge.literal x) w).symm.trans (g x w)
  exact ⟨n+n,PostBridge.compile M,PostBridge.base q,Guarded.all h (column law h)⟩

theorem discharge (initial : Link.Ready) (paid : Link.PaidAll) :
    (∀ w, seed w=outer (w.foldr bit Z) ∧
      SizeH.nodes (seed w)=1315029+648*w.length ∧ height (seed w)=4317+30*w.length) ∧
    ∃ (n : Nat) (T : Tape.TM n) (q : Fin n),
      let p := file q (Blocks.twin T)
      Program q T interpreter ∧
      Primrec₂ (fun c x => Syntax.code (tree p (frame c x))) ∧
      (∀ c x, Index.number (frame c x)=c ∧ Index.rest (frame c x)=x ∧
        Facts (tree p (frame c x)) (applyCode c x)) ∧
      ∀ f : Word →. Word, Partrec f ↔ ∃ c : Code, ∀ x,
        Facts (tree p (frame c x)) (f x) := by
  obtain ⟨n,T,q,s,d⟩ := choose (Link.laws initial paid)
  let p := file q (Blocks.twin T)
  refine ⟨fun w => ⟨Physical.fold w,Physical.measures w⟩,n,T,q,s,
    (Result.prim p).comp₂ Index.framePrim,?_,?_⟩
  · intro c x
    refine ⟨(Index.recover c x).1,(Index.recover c x).2,?_⟩
    rw [← Index.evalAt]
    exact d _
  intro f
  constructor
  · intro h
    obtain ⟨c,e⟩ := (Index.allPrograms f).mp h
    refine ⟨c,fun x => ?_⟩
    rw [← e x]
    exact d _
  · rintro ⟨c,h⟩
    exact WordRoot.reverse (p:=p) (c:=c) (fun x => (h x).direct)

end
#print axioms Fixed50.Guarded.column
#print axioms Fixed50.Guarded.choose
#print axioms Fixed50.Guarded.discharge
end Fixed50.Guarded
