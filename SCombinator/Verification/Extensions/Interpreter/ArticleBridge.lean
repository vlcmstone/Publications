import ArticleDilate
import ArticlePeel

/- The two inclusions have different decreasing measures. Forward,
   use the remaining binary machine time. Backward, use the number
   of producer instructions, paying the mandatory tag move first. -/
namespace ArticleBridge
open ArticleNamed Fixed50 Relay ArticleControl ArticleSlide ArticleEnter ArticleDilate
open ArticlePeel (pick)
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
noncomputable section
variable {n : Nat} (T : Tape.TM n) (q : Fin n)
def reached (v : Tape.Cfg n) (i : Nat) (u : Word) : Prop :=
  let c := Tape.trace T v i
  T c.q c.a=none ∧ LogProof.readTape (c.a::c.right)=u

theorem terminal (p : Fin n) (l r y : Word) (h : T p (Tape.top r)=none) :
    (∃ i, Runs (table T q) (inspect p l r) i y) ↔
      y=pick 29 (LogProof.readTape (Tape.top r::r.tail)) := by
  rw [(finish T q p l r h).iff]
  exact ArticlePeel.read T q (Tape.top r::r.tail) (rim l.reverse) [] y 29

theorem forward (p : Fin n) (l r u : Word) (i : Nat)
    (e : reached T (virtual p l r) i u) :
    ∃ k, Runs (table T q) (actual p l r) k (pick 29 u) := by
  induction i generalizing p l r with
  | zero =>
    change T p (Tape.top r)=none ∧ LogProof.readTape (Tape.top r::r.tail)=u at e
    obtain ⟨_,v⟩ := (terminal T q p l r _ e.1).mpr (congrArg (pick 29) e.2.symm)
    exact ⟨_,.more (beginStep T q p l r) v⟩
  | succ i ih =>
    change reached T (Tape.next T (virtual p l r)) i u at e
    cases t : T p (Tape.top r) with
    | none =>
      have same : Tape.next T (virtual p l r)=virtual p l r := by
        simp [Tape.next,virtual,t]
      rw [same] at e
      exact ih p l r e
    | some a =>
      obtain ⟨s,b,d⟩ := a
      obtain ⟨l',r',g,f⟩ := simulate T q p l r s b d t
      have move' : Tape.next T (virtual p l r) = virtual s l' r' := by
        rw [← g,Tape.next]
        simp only [virtual,t]
      rw [move'] at e
      obtain ⟨_,v⟩ := f.iff.mpr (ih s l' r' e)
      exact ⟨_,.more (beginStep T q p l r) v⟩

theorem backward (p : Fin n) (l r y : Word) (k : Nat)
    (e : Runs (table T q) (actual p l r) k y) :
    ∃ u, LogProof.Result T (virtual p l r) u ∧ y=pick 29 u := by
  induction k using Nat.strongRecOn generalizing p l r with
  | ind k ih =>
    obtain ⟨j,eq,f⟩ := undo (beginStep T q p l r) e
    rw [act] at f
    cases t : T p (Tape.top r) with
    | none => exact ⟨_,⟨0,t,rfl⟩,(terminal T q p l r y t).mp ⟨j,f⟩⟩
    | some a =>
      obtain ⟨s,b,d⟩ := a
      obtain ⟨l',r',g,v⟩ := simulate T q p l r s b d t
      obtain ⟨i,h,m⟩ := v.pull f
      obtain ⟨u,⟨z,w⟩,a⟩ := ih i (by omega) s l' r' m
      refine ⟨u,⟨z+1,?_⟩,a⟩
      have move' : Tape.next T (virtual p l r) = virtual s l' r' := by
        rw [← g,Tape.next]
        simp only [virtual,t]
      rw [Tape.trace,move']
      exact w

theorem graph (x y : Word) :
    ArticleProducer.Returns (program (table T q) (start q))
      (ArticleProducer.initial (count (Key n)) x) y ↔
    ∃ u, LogProof.Result T (Contract.input q (Standard.input x)) u ∧ y=pick 29 u := by
  rw [ArticleNamed.compile,(ready T q x).iff]
  constructor
  · rintro ⟨k,g⟩
    exact backward T q q [] (Standard.input x) y k g
  · rintro ⟨u,⟨i,e⟩,rfl⟩
    exact forward T q q [] (Standard.input x) u i e

theorem base (h : WordRoot.SourceLaw q T Index.interpreter) :
    ArticleAssemble.Standard (program (table T q) (start q)) := by
  intro x y
  rw [graph]
  constructor
  · rintro ⟨u,g,rfl⟩
    obtain ⟨v,f,rfl⟩ := (h x u).mp g
    rw [ArticlePeel.literal]
    exact f
  · exact fun g => ⟨_,(h x _).mpr ⟨y,g,rfl⟩,(ArticlePeel.literal y).symm⟩

theorem one : ArticleFactor.One := by
  obtain ⟨_,A,p,r⟩ := Single.historicalSource
  exact ⟨_,_,base A p r⟩

theorem effective : ArticleFactor.Effective := ArticleFactor.oneIff.mp one

end
end ArticleBridge
#print axioms ArticleBridge.graph
#print axioms ArticleBridge.base
#print axioms ArticleBridge.one
#print axioms ArticleBridge.effective
