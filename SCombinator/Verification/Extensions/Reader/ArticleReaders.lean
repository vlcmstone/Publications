import ArticleTransfer

/- Read the identical seed for every conclusion.  The unconditioned
   converse does not require the interpreter invariant, a well-formed
   producer, an effective compiler of producers, or a nonempty domain. -/
namespace ArticleReaders
open Bare Relay Fixed50 Fixed50.Physical
open Fixed50.Single (Raw z startTree)

open LinearBridge (literal)
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192

variable (machine : Tape.TM 828)

def p := file (0 : Fin 828) (Blocks.twin machine)
def tree (v x : Word) := startTree machine v x

theorem load (v x : Word)
    (len : (p machine).length = 66552) :
    let k := p machine
    Quiet (start k (z v x)) (preamble k) (scan k (z v x)) ∧
    (preamble k).length = 133106 ∧ keep (preamble k) = [50] ∧ 8 ∉ preamble k := by
  obtain ⟨a,b,c⟩ := Fixed50.loading (p machine) (z v x)
  rw [len] at b
  exact ⟨a,b,c⟩

theorem encoding : Primrec₂ (fun v x => Syntax.code (tree machine v x)) := by
  have b : Primrec₂ (fun v x => z v x) :=
    Primrec.list_append.comp ((Input.primRaw.comp LinearBridge.primLiteral).comp₂ Index.putPrim)
      (.const [false,true,true])
  have e : Primrec₂ (fun v x => channel (p machine) (z v x)) :=
    Primrec.list_append.comp (.const (Input.raw (p machine)))
      (Primrec.list_cons.comp (.const false) b)
  exact Physical.encoder.comp₂ e

theorem reverseGraph (v : Word) (f : Word →. Word)
    (h : ∀ x y, y ∈ f x ↔ Measured.Sees (tree machine v x) y) : Partrec f := by
  have j := Measured.partialReader (tree machine v) ((encoding machine).comp (.const v) Primrec.id).to_comp
  exact j.of_eq fun x => Part.ext (fun y => (Measured.graph _ _).trans (h x y).symm)

theorem measured {a : Tree} {f : Word →. Word} {x : Word}
    (h : Observable.Computes a f x) : Measured.answer a=f x := by
  apply Part.ext
  intro y
  have d := h.finiteState y
  simp only [Observable.inputOnly h.active] at d
  exact (Measured.graph a y).trans ((Measured.observes a y).trans d.symm)

theorem reverse (v : Word) (f : Word →. Word)
    (h : ∀ x, Observable.Computes (tree machine v x) f x) : Partrec f :=
  reverseGraph machine v f (fun x y => by rw [← Measured.graph,measured (h x)])

theorem times (v x w : Word) :
    Raw machine v x w ↔ ∃ j, RawTime.At (tree machine v x) w j :=
  RawTime.source 0 (Blocks.twin machine) (z v x)

theorem network (v x : Word) :
    Conclusion.Network (0 : Fin 828) (Blocks.twin machine) (z v x) ∧
    ∀ i, Observable.read (Observable.state (tree machine v x) i) =
      CellStream.decode (Observable.bits (tree machine v x) i) :=
  Single.sameTable machine v x

theorem three {v x : Word} {f : Word →. Word}
    (r : ∀ w, Raw machine v x w ↔ Parity.encoded f x w) :
    SameAnswer.MatchAt (tree machine v x) (f x) := by
  let a := tree machine v x
  have g : Observable.Computes a f x := Single.functional machine v f x r
  have link (w : Word) : (∃ j, RawTime.At a w j) ↔
      ∃ y, y ∈ f x ∧ w=literal y := (times machine v x w).symm.trans (r w)
  have both (i : Nat) := (network machine v x).2 i
  refine ⟨g.active,fun i => ⟨g.agreement i,both i⟩,measured g,?_,?_⟩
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
      obtain ⟨j,h⟩ := (link (literal y)).mpr ⟨y,d,rfl⟩
      obtain ⟨k,e,_⟩ := g.success y d
      have eq : j=k := (e.2.2.1 j).mp
        ((Observable.trajectory g.active j).2.2.2.2.2.mp ((h.once j).mpr rfl))
      subst k
      exact ⟨j,⟨h,e⟩,fun i t => (RawTime.exclusive t.1 h).1⟩
    · rintro ⟨j,⟨h,_⟩,_⟩
      obtain ⟨u,d,e⟩ := (link (literal y)).mp ⟨j,h⟩
      exact (Single.injectLiteral e).symm ▸ d

theorem answers {v x : Word} {f : Word →. Word}
    (r : ∀ w, Raw machine v x w ↔ Parity.encoded f x w) :
    AnswersAt (tree machine v x) f x := by
  have s := three machine r
  exact ⟨Single.functional machine v f x r,
    fun _ _ z _ k _ => Compact.point s k z,fun _ d => Compact.date s d⟩
end
end ArticleReaders
#print axioms ArticleReaders.load
#print axioms ArticleReaders.encoding
#print axioms ArticleReaders.reverseGraph
#print axioms ArticleReaders.reverse
#print axioms ArticleReaders.times
#print axioms ArticleReaders.network
#print axioms ArticleReaders.three
#print axioms ArticleReaders.answers
