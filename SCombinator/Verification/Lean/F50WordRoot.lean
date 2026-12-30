import F50Interpreter
import F50Evaluation

/- A small functional root. No extra multiway laws or hypotheses,
   no extrapolation from an input format to an output format. -/
namespace Fixed50.WordRoot
open Bare Relay Physical
open Nat.Partrec (Code)
open Fixed50.Result (tree)
open Fixed50.Index (interpreter frame applyCode)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def SourceLaw {n : Nat} (q : Fin n) (T : Tape.TM n) (f : Word →. Word) : Prop :=
  ∀ x w, LogProof.Result T (Contract.input q (Standard.input x)) w ↔
    ∃ y, y ∈ f x ∧ w=LinearBridge.literal y

structure Program {n : Nat} (q : Fin n) (T : Tape.TM n) (f : Word →. Word) : Prop where
  source : SourceLaw q T f
  listed : Source.serialize (Source.listing q T)=file q (Blocks.twin T)
  load : let p := file q (Blocks.twin T)
         ∀ x, Quiet (start p (Standard.input x)) (preamble p) (scan p (Standard.input x)) ∧
              (preamble p).length=2*p.length+2 ∧ keep (preamble p)=[50] ∧ 8 ∉ preamble p
  raw : ∀ x, JointGraph.Both (tree (file q (Blocks.twin T)) x) (Parity.encoded f x)
  decoded : ∀ x, Observable.Computes (tree (file q (Blocks.twin T)) x) f x
  measured : ∀ x, Measured.answer (tree (file q (Blocks.twin T)) x)=f x

theorem lift {n : Nat} {q : Fin n} {T : Tape.TM n} {f : Word →. Word}
    (h : SourceLaw q T f) : Program q T f := by
  let p := file q (Blocks.twin T)
  have both (x : Word) : JointGraph.Both (tree p x) (Parity.encoded f x) ∧
      Numeric.sync (tree p x) (Parity.encoded f x) :=
    Main.together T q (Standard.input x) (R:=Parity.encoded f x) (h x)
  refine ⟨h,Source.exactFile q T,fun _ => Fixed50.loading _ _,fun x => (both x).1,?_,?_⟩
  · intro x
    obtain ⟨b,s⟩ := both x
    exact Observable.output b s (Assembly.timing f x _ b s)
  · intro x
    exact Part.ext (fun y => (Measured.graph _ _).trans
      ((Measured.observes _ _).trans (Stream.decoded (both x).2 y).symm))

theorem compile {f : Word →. Word} (h : Partrec f) :
    ∃ (n : Nat) (T : Tape.TM n) (q : Fin n), Program q T f := by
  obtain ⟨n,q,M,g⟩ := LinearBridge.linearPost h
  refine ⟨n+n,PostBridge.compile M,PostBridge.base q,lift ?_⟩
  intro x w
  exact (Input.bridge M q (LinearBridge.literal x) w).symm.trans (g x w)

theorem direct (f : Word →. Word) :
    Partrec f ↔ ∃ (n : Nat) (T : Tape.TM n) (q : Fin n), Program q T f := by
  refine ⟨compile,?_⟩
  rintro ⟨n,T,q,h⟩
  exact (Measured.fileRec (file q (Blocks.twin T))).of_eq h.measured

/-- This direction makes no use of the simulation of any source. -/
theorem reverse {p : Word} {c : Code} {f : Word →. Word}
    (h : ∀ x y, y ∈ f x ↔ Measured.Sees (tree p (frame c x)) y) : Partrec f := by
  have g : Primrec (fun x => Syntax.code (tree p (frame c x))) :=
    (Result.prim p).comp (Index.framePrim.comp (.const c) Primrec.id)
  refine (Measured.partialReader (fun x => tree p (frame c x)) g.to_comp).of_eq ?_
  exact fun x => Part.ext (fun y => (Measured.graph _ _).trans (h x y).symm)

theorem fixed :
    (∀ w, seed w=outer (w.foldr bit Z) ∧
      SizeH.nodes (seed w)=1315029+648*w.length ∧ height (seed w)=4317+30*w.length) ∧
    (∀ f : Word →. Word, Partrec f ↔
      ∃ (n : Nat) (T : Tape.TM n) (q : Fin n), Program q T f) ∧
    ∃ (n : Nat) (T : Tape.TM n) (q : Fin n),
      let p := file q (Blocks.twin T)
      Program q T interpreter ∧
      Primrec₂ (fun c x => Syntax.code (tree p (frame c x))) ∧
      (∀ c x, Measured.answer (tree p (frame c x))=applyCode c x) ∧
      ∀ f : Word →. Word, Partrec f ↔ ∃ c : Code, ∀ x y, y ∈ f x ↔
        ∃ b t, Measured.Record (tree p (frame c x)) b t ∧
          Observable.run Observable.initial b=Character.output y := by
  obtain ⟨n,T,q,s⟩ := compile Index.interpreterRec
  let p := file q (Blocks.twin T)
  refine ⟨fun w => ⟨Physical.fold w,Physical.measures w⟩,direct,n,T,q,s,
    (Result.prim p).comp₂ Index.framePrim,fun c x =>
      (s.measured (frame c x)).trans (Index.evalAt c x),?_⟩
  intro f
  constructor
  · intro h
    obtain ⟨c,e⟩ := (Index.allPrograms f).mp h
    refine ⟨c,fun x y => ?_⟩
    rw [← e x,← s.measured (frame c x)]
    exact Measured.graph _ _
  · rintro ⟨c,g⟩
    exact reverse (p:=p) (c:=c) g

end

#print axioms Fixed50.WordRoot.lift
#print axioms Fixed50.WordRoot.compile
#print axioms Fixed50.WordRoot.direct
#print axioms Fixed50.WordRoot.reverse
#print axioms Fixed50.WordRoot.fixed
end Fixed50.WordRoot
