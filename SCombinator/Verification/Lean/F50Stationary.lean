import F50TerminalView
import F50TrialReader

/- Across any number of further H and LO steps, locate the request
   afresh. Its contents, the archive and the trial sequence stay exact.
   For a free descendant we only assert the product and the answer. -/
namespace Fixed50.Stationary
open Bare Bare.Tree Relay Physical Free
open Fixed50.FinalCone (atEnd argument)
open Fixed50.Receipt (First account extract)
open Fixed50.ReceiptRoot (Replay)
open Fixed50.Result (tree)
open Fixed50.Observable (state bits decodeBits)
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 12288

def locate (t : Tree) := (argument t).getD S
def record (t : Tree) := Strip.read (locate t)
def sourcePair (t : Tree) : Option (Word × Word) :=
  (Recall.readRaw (Boot.seed controller (record t).base)).map fun v =>
    (v.1,Standard.out (LogProof.readTape v.2))
def trials (t : Tree) := TrialReader.read (Votes.bits (locate t))

variable {a t u : Tree} {i j n : Nat} {q : Fin n} {T : Tape.TM n} {x y p : Word}
  {f : Word →. Word}

theorem freeze (e : First (tree p x) i t) (v : Replay p (Standard.input x) t) (j : Nat) :
    let a := tree p x
    let u := state a (i+j)
    orbit a (i+j) = some u ∧ LeftmostH.iter a (i+j) = some u ∧
    argument u = some (extract t) ∧ record u = account t ∧
    sourcePair u = some (p,x) ∧ (trials u).control.val = 50 ∧
    (trials u).tags = (account t).ids ∧ (trials u).word = (account t).out ∧
    TerminalView.read u = some (Standard.out (account t).out) := by
  let a := tree p x
  obtain ⟨r,h,d⟩ := TerminalView.form (p:=p) (z:=Standard.input x) e v
  have g : orbit a i = some (atEnd (extract t) r) := e.1.2.1.trans (congrArg some h)
  obtain ⟨b,w,vb,o,l,iv,r₁,_⟩ := FinalCone.unchanged d g j
  have k : locate w = extract t := by rewrite [locate,r₁]; rfl
  have u : record w = account t := by rewrite [record,k]; rfl
  have z : trials w = TrialReader.read (Decisions.stream t) := by
    rewrite [trials,k]; rfl
  have acc := Decisions.actual (p:=p) (z:=Standard.input x) e v
  obtain ⟨c,f,bitsOk⟩ := TrialReader.checked acc
  have active := (LastFlag.three b).mpr (Fibre.never.down (Free.path vb)).wide
  have raw : LastFlag.answer w = some (account t).out := by
    simp [LastFlag.answer,iv,active,Lock.stable d.1 (Free.same _)]
  dsimp only
  rw [Observable.atTime o]
  refine ⟨o,l,r₁,u,?_,?_,?_,?_,?_⟩
  · rw [sourcePair,u]
    exact TrialReader.input v.1
  · rw [z,c]
  · rw [z,f]
  · rw [z,bitsOk]
  · rewrite [TerminalView.read,raw]; rfl

def Stable (a : Tree) (p x y : Word) (i : Nat) (t : Tree) : Prop :=
  First a i t ∧ Replay p (Standard.input x) t ∧ Observable.Event a y i ∧
    (∀ v, Path a v → Beacon.On v → TerminalView.read v = some y) ∧
    ∀ j, let u := state a (i+j)
         argument u = some (extract t) ∧ record u = account t ∧ sourcePair u = some (p,x) ∧
         (trials u).control.val = 50 ∧ (trials u).tags = (account t).ids ∧
         Standard.out (trials u).word = y ∧
         TerminalView.read u = some y ∧ decodeBits (bits a (i+j)) = some y

theorem reach (s : WordRoot.Program q T f) (x y : Word) :
    let p := file q (Blocks.twin T)
    y ∈ f x ↔ ∃ i t, Stable (tree p x) p x y i t := by
  let p := file q (Blocks.twin T)
  let a := tree p x
  have d := ReceiptRoot.verified s
  constructor
  · intro j
    obtain ⟨k,b,e,v⟩ := (d.1 x y).mp j
    obtain ⟨r,ev⟩ := d.2 x k b e
    rw [v] at ev
    refine ⟨k,b,e,r,ev,?_,?_⟩
    · intro u g on
      obtain ⟨l,h,g'⟩ := TerminalView.form (p:=p) (z:=Standard.input x) e r
      have t₁ : Beacon.Trace k a (atEnd (extract b) l) :=
        Eq.mp (congrArg (Beacon.Trace k a) h) e.1.1
      have k₁ := (LastFlag.complete g' ((FinalCone.illuminated t₁ u).mp ⟨g,on⟩)).1
      rw [TerminalView.read,k₁,Option.map_some,v]
    · intro m
      obtain ⟨_,_,u,a₁,b₁,c,g,h,k₁⟩ := freeze (p:=p) (x:=x) e r m
      exact ⟨u,a₁,b₁,c,g,(congrArg Standard.out h).trans v,
        k₁.trans (congrArg some v),(ev.2.1 (k+m) (Nat.le_add_right k m)).2.1⟩
  · rintro ⟨k,t,h⟩
    exact ((s.decoded x).unrestricted y).mpr ⟨_,Free.path (Observable.trajectory
      (s.decoded x).active k).1,(h.2.2.1.2.1 k (Nat.le_refl k)).1⟩

theorem fixed (f : Word →. Word) :
    Partrec f ↔ ∃ (n : Nat) (T : Tape.TM n) (q : Fin n),
      let p := file q (Blocks.twin T)
      WordRoot.Program q T f ∧
      ∀ x y, y ∈ f x ↔ ∃ i t, Stable (tree p x) p x y i t := by
  constructor
  · intro h
    obtain ⟨n,T,q,s⟩ := WordRoot.compile h
    exact ⟨n,T,q,s,reach s⟩
  · rintro ⟨n,T,q,s,_⟩
    exact (WordRoot.direct f).mpr ⟨n,T,q,s⟩

end

#print axioms Fixed50.Stationary.freeze
#print axioms Fixed50.Stationary.reach
#print axioms Fixed50.Stationary.fixed
end Fixed50.Stationary
