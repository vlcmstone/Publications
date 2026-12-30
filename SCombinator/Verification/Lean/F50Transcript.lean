import F50RecordLaws

/- A source-level table and the two physical bank laws suffice. All reads
   in Visible are simultaneous. The graph at the very end only quantifies
   over the code, the input, the output and the date of observation. -/
namespace Fixed50.Transcript
open Bare Relay
open Nat.Partrec (Code)
open Fixed50.Index (interpreter frame)
open Fixed50.Result (tree)
open Fixed50.WordRoot (SourceLaw Program)
open Fixed50.SameAnswer (MatchAt)
open Fixed50.Recorded (Visible)
open Fixed50.Observable (state bits read)
open LinearBridge (literal)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12288

variable {n : Nat} {q : Fin n} {T : Tape.TM n} {f : Word →. Word}
variable (bank : Simulation.Laws)
include bank

theorem lift (h : SourceLaw q T f) : Program q T f := by
  let p := file q (Blocks.twin T)
  have both (x : Word) : JointGraph.Both (tree p x) (Parity.encoded f x) ∧
      Numeric.sync (tree p x) (Parity.encoded f x) :=
    ⟨Result.tapeOfLaws bank q (Blocks.twin T) (Standard.input x) (h x),
      Coverage.tape bank T q (Standard.input x) (h x)⟩
  refine ⟨h,Source.exactFile q T,fun _ => Fixed50.loading _ _,fun x => (both x).1,?_,?_⟩
  · intro x
    obtain ⟨b,s⟩ := both x
    exact Observable.output b s (Assembly.timing f x _ b s)
  · intro x
    exact Part.ext (fun y => (Measured.graph _ _).trans
      ((Measured.observes _ _).trans (Stream.decoded (both x).2 y).symm))

theorem joint (s : Program q T f) (x : Word) :
    MatchAt (tree (file q (Blocks.twin T)) x) (f x) := by
  let a := tree (file q (Blocks.twin T)) x
  have g : Observable.Computes a f x := s.decoded x
  have sy : Numeric.sync a (Parity.encoded f x) :=
    Coverage.tape bank T q (Standard.input x) (s.source x)
  have link (w : Word) : (∃ j, RawTime.At a w j) ↔
      ∃ y, y ∈ f x ∧ w=literal y := by
    refine ⟨?_, RawTime.signal (s.raw x) sy⟩
    rintro ⟨k,h⟩
    obtain ⟨u,v,_⟩ := h.after k (Nat.le_refl _)
    exact ((s.raw x).2 w).2.2.1.mpr ⟨_,Free.path (Observable.trajectory h.active k).1,u,v⟩
  have both (i : Nat) : read (state a i)=CellStream.decode (bits a i) :=
    CellStream.simultaneous (s.raw x) sy i
  refine ⟨g.active,fun i => ⟨g.agreement i,both i⟩,s.measured x,?_,?_⟩
  · apply Part.ext
    intro y
    refine (TotalReader.graph a y).trans ((TotalReader.active a g.active y).trans ?_)
    refine Iff.trans ?_ (g.finiteState y).symm
    unfold CellStream.Sees
    apply exists_congr
    intro i
    rw [← Character.checked,Observable.online,← Observable.sealed]
    exact iff_of_eq (congrArg (fun v => v=some y) ((both i).symm.trans (g.agreement i)))
  · intro y
    constructor
    · intro d
      obtain ⟨j,h⟩ := (link (literal y)).mpr ⟨y,d,rfl⟩
      obtain ⟨k,v,_⟩ := g.success y d
      have e : j=k := (v.2.2.1 j).mp
        ((Observable.trajectory g.active j).2.2.2.2.2.mp ((h.once j).mpr rfl))
      subst k
      exact ⟨j,⟨h,v⟩,fun i t => (RawTime.exclusive t.1 h).1⟩
    · rintro ⟨j,⟨h,_⟩,_⟩
      obtain ⟨u,d,e⟩ := (link (literal y)).mp ⟨j,h⟩
      have t := congrArg Standard.out e
      rw [Standard.recoverWord,Standard.recoverWord] at t
      rw [t]
      exact d

theorem event (s : Program q T f) (x y : Word) :
    let p := file q (Blocks.twin T)
    y ∈ f x ↔ ∃! i, Visible (tree p x) p x y i := by
  intro p
  have r := AgreementAfter.dataUsing bank s x y
  constructor
  · intro d
    obtain ⟨i,t,u,m,b⟩ := r.mp d
    obtain ⟨k,⟨g,l⟩,_⟩ := Compact.date (joint bank s x) d
    have same : i=k :=
      (g.1.2.2.1 i).mp ((u.2.2.1.2.2.1 i).mpr rfl)
    subst k
    refine ⟨i,⟨t,u,m,b,g,l,?_⟩,?_⟩
    · exact fun _ path on =>
        AgreementAfter.resumedUsing bank (p:=p) (x:=x) u.1 u.2.1 path on
    · rintro j ⟨z,k,_⟩
      exact (Receipt.unique k.1 u.1).1
  · rintro ⟨i,⟨t,u,m,b,_⟩,_⟩
    exact r.mpr ⟨i,t,u,m,b⟩

theorem column (h : SourceLaw q T f) (x y : Word) :
    let p := file q (Blocks.twin T)
    y ∈ f x ↔ ∃! i, Visible (tree p x) p x y i :=
  event bank (lift bank h) x y

theorem graph (s : Program q T interpreter) (f : Word →. Word) :
    let p := file q (Blocks.twin T)
    Partrec f ↔ ∃ c : Code, ∀ x y, y ∈ f x ↔
      ∃! i, Visible (tree p (frame c x)) p (frame c x) y i := by
  intro p
  rw [Index.allPrograms]
  apply exists_congr
  intro c
  constructor
  · intro h x y
    rw [← h x]
    exact event bank s _ _
  · intro h x
    exact Part.ext (fun y => (event bank s (frame c x) y).trans (h x y).symm)

end
#print axioms Fixed50.Transcript.lift
#print axioms Fixed50.Transcript.joint
#print axioms Fixed50.Transcript.event
#print axioms Fixed50.Transcript.column
#print axioms Fixed50.Transcript.graph
end Fixed50.Transcript
