import F50Single

/- Observer half of a compositional replay. The hypothesis is precisely
   the raw graph and its temporal synchronization for the chosen table.
   Neither the 47 closed calculations nor a word filter are assumed. -/
namespace Fixed50.Guarded
open Bare Relay Physical
open Fixed50.Result (tree)
open Fixed50.WordRoot (SourceLaw Program)
open Fixed50.Observable (bits state read)
open Relay.Parity (encoded)
open LinearBridge (literal)
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

variable {n : Nat} {T : Tape.TM n} {q : Fin n} {f : Word →. Word}

def Column (q : Fin n) (T : Tape.TM n) (f : Word →. Word) : Prop :=
  let p := file q (Blocks.twin T)
  ∀ x, JointGraph.Both (tree p x) (encoded f x) ∧
    Numeric.sync (tree p x) (encoded f x)

theorem load (h : SourceLaw q T f) (c : Column q T f) : Program q T f := by
  refine ⟨h,Source.exactFile q T,fun _ => Fixed50.loading _ _,fun x => (c x).1,?_,?_⟩
  · intro x
    obtain ⟨b,t⟩ := c x
    exact Observable.output b t (Assembly.timing f x _ b t)
  · intro x
    exact Part.ext (fun y => (Measured.graph _ _).trans
      ((Measured.observes _ _).trans (Stream.decoded (c x).2 y).symm))

theorem common (p : Program q T f) (c : Column q T f) (x : Word) :
    SameAnswer.MatchAt (tree (file q (Blocks.twin T)) x) (f x) := by
  let a := tree (file q (Blocks.twin T)) x
  have g : Observable.Computes a f x := p.decoded x
  obtain ⟨b,s⟩ := c x
  have both (i : Nat) : read (state a i)=CellStream.decode (bits a i) :=
    CellStream.simultaneous b s i
  refine ⟨g.active,fun i => ⟨g.agreement i,both i⟩,p.measured x,?_,?_⟩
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
      obtain ⟨j,h⟩ := RawTime.signal (w:=literal y) b s ⟨y,d,rfl⟩
      obtain ⟨k,v,_⟩ := g.success y d
      have e : j=k := (v.2.2.1 j).mp
        ((Observable.trajectory g.active j).2.2.2.2.2.mp ((h.once j).mpr rfl))
      subst k
      exact ⟨j,⟨h,v⟩,fun i t => (RawTime.exclusive t.1 h).1⟩
    · rintro ⟨j,⟨h,_⟩,_⟩
      obtain ⟨on,w,_⟩ := h.after j (Nat.le_refl j)
      obtain ⟨u,d,e⟩ := (b.2 (literal y)).2.2.1.mpr
        ⟨_,Free.path (Observable.trajectory g.active j).1,on,w⟩
      have t := congrArg Standard.out e
      rw [Standard.recoverWord,Standard.recoverWord] at t
      rw [t]
      exact d

theorem all (h : SourceLaw q T f) (c : Column q T f) :
    Program q T f ∧ ∀ x, Single.Facts (tree (file q (Blocks.twin T)) x) (f x) := by
  have p := load h c
  refine ⟨p,fun x => ?_⟩
  have v := common p c x
  refine ⟨Nine.correct (f:=f) (p:=file q (Blocks.twin T)) p.raw x,v,
    ?_,?_,Single.onRecord v,(p.decoded x).divergence⟩
  · intro y
    rw [← v.early]
    exact Measured.graph _ _
  · intro y
    rw [← v.complete]
    exact TotalReader.graph _ _

end

#print axioms Fixed50.Guarded.load
#print axioms Fixed50.Guarded.common
#print axioms Fixed50.Guarded.all
end Fixed50.Guarded
