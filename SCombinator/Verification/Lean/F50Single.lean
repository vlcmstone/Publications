import F50SameAnswer
import F50DecodedRoot

/- The concrete 0..8 detector, both parity readers and all four
   graphs on one physical seed. No premise about the machine or the
   behavior of the source is supplied by the user of 'terminal'. -/
namespace Fixed50.Single
open Bare Relay Physical
open Nat.Partrec (Code)
open Fixed50.Index (interpreter applyCode frame)
open Fixed50.Result (tree)
open Fixed50.SameAnswer (MatchAt)
open Fixed50.WordRoot (Program)
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192

theorem concrete (t : Tree) : Nine.reply t=Observable.read t := by
  rw [Nine.reply,Nine.state]
  unfold Observable.read
  cases Beacon.detect t <;> rfl

structure Facts (a : Tree) (r : Part Word) : Prop where
  numeric : Nine.Correct a r
  common : MatchAt a r
  direct : ∀ y, y ∈ r ↔ Measured.Sees a y
  cells : ∀ y, y ∈ r ↔ TotalReader.accepts a y
  point : ∀ b t, Measured.Record a b t →
    Nine.reply t=Character.decode (Observable.run Observable.initial b) ∧
    Nine.reply t=Character.decode (CellStream.run CellStream.initial b)
  never : (¬∃ y, y ∈ r) → Observable.Never a

theorem onRecord {a : Tree} {r : Part Word} (h : MatchAt a r)
    (b : Word) (t : Tree) (u : Measured.Record a b t) :
    Nine.reply t=Character.decode (Observable.run Observable.initial b) ∧
    Nine.reply t=Character.decode (CellStream.run CellStream.initial b) := by
  obtain ⟨e,d⟩ := Measured.exactRecord u
  rw [Observable.parities h.live] at d
  have g := h.agreement b.length
  rw [Observable.atTime e,d] at g
  rw [concrete,Observable.online]
  exact g

theorem run {n : Nat} {T : Tape.TM n} {q : Fin n} {f : Word →. Word}
    (s : Program q T f) (x : Word) :
    Facts (tree (file q (Blocks.twin T)) x) (f x) := by
  have v := SameAnswer.simultaneous s x
  refine ⟨Nine.correct (f:=f) (p:=file q (Blocks.twin T)) s.raw x,v,
    ?_,?_,onRecord v,(s.decoded x).divergence⟩
  · intro y
    rw [← v.early]
    exact Measured.graph _ _
  · intro y
    rw [← v.complete]
    exact TotalReader.graph _ _

theorem terminal :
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
  obtain ⟨n,T,q,s,g,_,_⟩ := SameAnswer.fixed
  let p := file q (Blocks.twin T)
  refine ⟨fun w => ⟨Physical.fold w,Physical.measures w⟩,n,T,q,s,g,?_,?_⟩
  · intro c x
    refine ⟨(Index.recover c x).1,(Index.recover c x).2,?_⟩
    rw [← Index.evalAt]
    exact run s _
  intro f
  constructor
  · intro h
    obtain ⟨c,e⟩ := (Index.allPrograms f).mp h
    refine ⟨c,fun x => ?_⟩
    rw [← e x]
    exact run s _
  · rintro ⟨c,d⟩
    exact WordRoot.reverse (p:=p) (c:=c) (fun x => (d x).direct)

end
#print axioms Fixed50.Single.concrete
#print axioms Fixed50.Single.onRecord
#print axioms Fixed50.Single.run
#print axioms Fixed50.Single.terminal
end Fixed50.Single
