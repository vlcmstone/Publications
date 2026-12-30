import ArticleCore

/- A single instance of the physical simulation and its synchronized
   observation suffices to obtain the complete three-reader diagram.
   In particular the unfiltered answer need not be simulated again. -/
namespace ArticleDirect
open Bare Relay Fixed50 Fixed50.Physical
open Fixed50.Single (Raw Realizes z)
open ArticleProducer (Halts Legal)
open ArticleReaders (tree)
open ArticlePhysical (machine)
open LinearBridge (literal)
open Nat.Partrec (Code)
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

variable {T : Tape.TM 828} {v x : Word} {f : Word →. Word}

theorem readers (r : ∀ w, Raw T v x w ↔ Parity.encoded f x w) :
    Observable.Computes (tree T v x) f x ∧ SameAnswer.MatchAt (tree T v x) (f x) := by
  let a := tree T v x
  have b := Result.tapeOfLaws Reserves.laws (0 : Fin 828) (Blocks.twin T)
    (z v x) (R:=Parity.encoded f x) r
  have s := Coverage.tape Reserves.laws T (0 : Fin 828)
    (z v x) (R:=Parity.encoded f x) r
  have g : Observable.Computes a f x := Observable.output b s (Assembly.timing f x _ b s)
  have both (i : Nat) := Single.completed T v x i
  refine ⟨g,g.active,fun i => ⟨g.agreement i,both i⟩,ArticleReaders.measured g,?_,?_⟩
  · apply Part.ext
    intro y
    refine (TotalReader.graph a y).trans ((TotalReader.active a g.active y).trans ?_)
    refine Iff.trans ?_ (g.finiteState y).symm
    unfold CellStream.Sees
    apply exists_congr
    intro i
    rw [← Character.checked,Observable.online,← Observable.sealed]
    exact iff_of_eq (congrArg (fun u => u=some y) ((both i).symm.trans (g.agreement i)))
  · intro y
    constructor
    · intro d
      have h : Parity.encoded f x (literal y) := ⟨y,d,rfl⟩
      obtain ⟨j,t⟩ := RawTime.signal b s h
      obtain ⟨k,e,_⟩ := g.success y d
      have same : j=k := (e.2.2.1 j).mp
        ((Observable.trajectory g.active j).2.2.2.2.2.mp ((t.once j).mpr rfl))
      subst k
      exact ⟨j,⟨t,e⟩,fun i u => (RawTime.exclusive u.1 t).1⟩
    · rintro ⟨j,⟨t,_⟩,_⟩
      obtain ⟨u,p,_⟩ := t.after j (Nat.le_refl _)
      have val : Parity.encoded f x (literal y) :=
        (b.2 (literal y)).2.2.1.mpr ⟨_,Free.path (Observable.trajectory t.active j).1,u,p⟩
      obtain ⟨w,d,e⟩ := val
      exact (Single.injectLiteral e).symm ▸ d

theorem answers (r : ∀ w, Raw T v x w ↔ Parity.encoded f x w) :
    AnswersAt (tree T v x) f x := by
  obtain ⟨g,h⟩ := readers r
  exact ⟨g,fun _ _ z _ k _ => Compact.point h k z,fun _ d => Compact.date h d⟩

theorem law {a : Code → Word} (ok : ArticleGraph.Works a)
    (sim : Realizes T Halts Legal) : ArticleMain.Law T a := by
  have raw := ArticleCore.graph ok sim
  refine ⟨fun c => (ok c).1,raw,?_,?_⟩
  · intro f
    constructor
    · intro u
      obtain ⟨c,r⟩ := Index.indexOf u
      refine ⟨c,fun x => answers ?_⟩
      intro w
      have e := raw c x w
      unfold Parity.encoded at e ⊢
      rw [Index.resultOf r x] at e
      exact e
    · rintro ⟨c,g⟩
      exact ArticleReaders.reverse T (a c) f (fun x => (g x).1)
  · intro d s f
    constructor
    · intro u
      obtain ⟨c,r⟩ := Index.indexOf u
      refine ⟨c,fun x y => ?_⟩
      rw [← Index.resultOf r x]
      exact Compact.reads (readers (T:=T) (f:=Index.applyCode c) (x:=x) (v:=a c) (raw c x)).2 s
    · rintro ⟨c,g⟩
      exact ArticleConverse.anyFile T (a c) d s f g

theorem concrete {a : Code → Word} (ok : ArticleGraph.Works a)
    (p : Primrec a) (after : ArticleFinal.AfterLoad) :
    Primrec₂ (fun c x => Syntax.code (tree machine (a c) x)) ∧ ArticleMain.Law machine a :=
  ⟨ArticleGraph.effective p,law ok (ArticleCore.implemented after)⟩

end
end ArticleDirect
#print axioms ArticleDirect.readers
#print axioms ArticleDirect.answers
#print axioms ArticleDirect.law
#print axioms ArticleDirect.concrete
