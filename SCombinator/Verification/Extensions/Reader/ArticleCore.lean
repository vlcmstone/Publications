import ArticleFinal

/- Isolate two local computations from the global diagram.  This file
   has the very same conclusion and antecedents as ArticleFinal.concrete.
   Its proof does not read the 558 scan paths or choose an auxiliary TM. -/
namespace ArticleCore
open Bare Relay Fixed50 ArticleProducer ArticlePhysical ArticleWalk ArticleDispatch
open Fixed50.Single (Raw Realizes)
open LinearBridge (literal)
open Nat.Partrec (Code)
open ArticleReaders (tree)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem closed (b : Bool) : machine (664 : Fin 828) b = none := by
  rw [absent]
  cases b <;> decide +kernel

/-- All output tails beyond a successful separator are immaterial. -/
theorem readAt {c : C} {w : Word} (h : End c w) (i : Nat) :
    At c i (literal w) := by
  obtain ⟨q,r,g⟩ := h
  have stop : machine c.q c.a = none := by rw [q]; exact closed _
  have f : Tape.trace machine c i=c := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Tape.trace,show Tape.next machine c=c by simp [Tape.next,stop]]; exact ih
  unfold At
  rw [f]
  exact ⟨stop,by rw [g]; exact LogProof.framed _ _⟩

/-- The output relation over the two states of the simulation. A positive
    walk consumes the budget of a putative halt on the binary tape. -/
theorem bisect {n : Nat} {P : Program n} {x : Word} {R : State n → C → Prop}
    (h : Invariant P x R) (w : Word) :
    Raw machine (code P) x w ↔ ∃ y, Returns P (initial n x) y ∧ w=literal y := by
  obtain ⟨_,_,a,r⟩ := h.enter
  constructor
  · have go (i : Nat) (s : State n) (c : C) (k : R s c) (u : At c i w) :
        ∃ y, Returns P s y ∧ w=literal y := by
      induction i using Nat.strongRecOn generalizing s c with
      | ind i ih =>
        cases b : P s.q s.a with
        | none =>
          obtain ⟨_,_,l,g⟩ := h.finish _ _ k b
          obtain ⟨j,_,z⟩ := pull l u
          exact ⟨_,.stop b,z.2.symm.trans (readAt g j).2⟩
        | some op =>
          obtain ⟨_,_,l,g⟩ := h.moves _ _ _ k b
          obtain ⟨j,t,z⟩ := pull l u
          obtain ⟨y,v,e⟩ := ih j (by omega) _ _ g z
          exact ⟨y,.more b v,e⟩
    rintro ⟨i,v⟩
    obtain ⟨j,_,u⟩ := pull a (i:=i) (out:=w) v
    exact go j _ _ r u
  · have go {s : State n} {y : Word} (v : Returns P s y) (c : C) (k : R s c) :
        ∃ i, At c i (literal y) := by
      induction v generalizing c with
      | stop b =>
        obtain ⟨_,_,l,g⟩ := h.finish _ _ k b
        exact ⟨_,push l (readAt g 0)⟩
      | more b _ ih =>
        obtain ⟨_,_,l,g⟩ := h.moves _ _ _ k b
        obtain ⟨_,z⟩ := ih _ g
        exact ⟨_,push l z⟩
    rintro ⟨y,v,rfl⟩
    obtain ⟨_,z⟩ := go v _ r
    exact ⟨_,push a z⟩

theorem implemented (after : ArticleFinal.AfterLoad) : Realizes machine Halts Legal := by
  have h := ArticleFinal.loop after
  rintro v ⟨n,P,rfl⟩ x w
  constructor
  · intro r
    obtain ⟨_,s⟩ := h n P x
    obtain ⟨y,g,e⟩ := (bisect s w).mp r
    exact ⟨y,⟨n,P,rfl,g⟩,e⟩
  · rintro ⟨y,⟨m,Q,e,g⟩,d⟩
    obtain ⟨_,s⟩ := h m Q x
    rw [← e]
    exact (bisect s w).mpr ⟨y,g,d⟩

theorem graph {T : Tape.TM 828} {a : Code → Word} (ok : ArticleGraph.Works a)
    (sim : Realizes T Halts Legal) (c : Code) (x w : Word) :
    Raw T (a c) x w ↔ Parity.encoded (Index.applyCode c) x w := by
  rw [sim _ (ok c).1]
  exact exists_congr fun y => and_congr ((ok c).2 x y) Iff.rfl

theorem sameLaw {T : Tape.TM 828} {a : Code → Word} (ok : ArticleGraph.Works a)
    (sim : Realizes T Halts Legal) : ArticleMain.Law T a := by
  have raw := graph ok sim
  refine ⟨fun c => (ok c).1,raw,?_,?_⟩
  · intro f
    constructor
    · intro u
      obtain ⟨c,r⟩ := Index.indexOf u
      refine ⟨c,fun x => ArticleReaders.answers T ?_⟩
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
      exact Compact.reads (ArticleReaders.three T (f:=Index.applyCode c) (x:=x)
        (v:=a c) (raw c x)) s
    · rintro ⟨c,g⟩
      exact ArticleConverse.anyFile T (a c) d s f g

theorem concrete {a : Code → Word} (ok : ArticleGraph.Works a)
    (p : Primrec a) (after : ArticleFinal.AfterLoad) :
    Primrec₂ (fun c x => Syntax.code (tree machine (a c) x)) ∧ ArticleMain.Law machine a :=
  ⟨ArticleGraph.effective p,sameLaw ok (implemented after)⟩
end
end ArticleCore
#print axioms ArticleCore.closed
#print axioms ArticleCore.readAt
#print axioms ArticleCore.bisect
#print axioms ArticleCore.implemented
#print axioms ArticleCore.graph
#print axioms ArticleCore.sameLaw
#print axioms ArticleCore.concrete
