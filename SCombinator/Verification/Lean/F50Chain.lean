import F50GuardedLayer
import F50Link

/- The hypotheses of compose have separate, closed proofs. Its conclusion
   is the unchanged statement of Single.terminal. This file alone cannot
   be used to claim an unconditional result. -/
namespace Fixed50.Chain
open Bare Relay Physical
open Nat.Partrec (Code)
open Fixed50.Index (interpreter applyCode frame)
open Fixed50.Result (tree)
open Fixed50.WordRoot (SourceLaw Program)
open Fixed50.Single (Facts)
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

def Geometry := ∀ w, seed w=outer (w.foldr bit Z) ∧
  SizeH.nodes (seed w)=1315029+648*w.length ∧ height (seed w)=4317+30*w.length

def Source := ∃ (n : Nat) (T : Tape.TM n) (q : Fin n), SourceLaw q T interpreter

def Transfer := ∀ (n : Nat) (T : Tape.TM n) (q : Fin n),
  SourceLaw q T interpreter → Guarded.Column q T interpreter

def Claim : Prop :=
    (∀ w, seed w=outer (w.foldr bit Z) ∧
      SizeH.nodes (seed w)=1315029+648*w.length ∧ height (seed w)=4317+30*w.length) ∧
    ∃ (n : Nat) (T : Tape.TM n) (q : Fin n),
      let p := file q (Blocks.twin T)
      Program q T interpreter ∧
      Primrec₂ (fun c x => Syntax.code (tree p (frame c x))) ∧
      (∀ c x, Index.number (frame c x)=c ∧ Index.rest (frame c x)=x ∧
        Facts (tree p (frame c x)) (applyCode c x)) ∧
      ∀ f : Word →. Word, Partrec f ↔ ∃ c : Code, ∀ x,
        Facts (tree p (frame c x)) (f x)

theorem compose (geometry : Geometry) (src : Source) (move : Transfer) : Claim := by
  obtain ⟨n,T,q,h⟩ := src
  obtain ⟨s,d⟩ := Guarded.all h (move n T q h)
  let p := file q (Blocks.twin T)
  refine ⟨geometry,n,T,q,s,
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
#print axioms Fixed50.Chain.compose
end Fixed50.Chain
