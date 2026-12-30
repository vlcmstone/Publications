import F50ClockLock
import F50Accounted
import F50Minimal
import F50Settled

/- A single table for the code argument and the data.  The initial DAG
   bound applies to unfolded binary applications with immutable children.
   The final raw word is the literal encoding of the decoded answer. -/
namespace Fixed50.Resolved
open Bare Relay Physical
open Nat.Partrec (Code)
open Fixed50.Index (interpreter applyCode frame digits encodeAt)
open Fixed50.Result (tree)
open Fixed50.WordRoot (Program)
open Fixed50.Sharing (Graph size)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12288

variable {n : Nat} {q : Fin n} {T : Tape.TM n} {c : Code}
  {f : Word →. Word} {x y : Word}

def vertices (p : Word) (c : Code) (x : Word) :=
  size (seed []) + 30 + 60*p.length + 780*(2*(digits c).length+3+x.length)

def Optimum (p : Word) (c : Code) (x : Word) :=
  let a := tree p (frame c x)
  let m := vertices p c x
  (∀ (α : Type) (v : Finset α) (l : α → Tree), Graph v l a → m ≤ v.card) ∧
  ∃ (v : Finset Tree), Graph v id a ∧ v.card=m

theorem optimum (p : Word) (c : Code) (x : Word) : Optimum p c x := by
  let w := channel p (Standard.input (frame c x))
  have g : size (seed w)+4317=size (seed []) + height (seed w) :=
    (Sharing.joint w).2.2
  have ht : height (seed w) = 4347+60*p.length+780*(2*(digits c).length+3+x.length) :=
    (Index.indexedSize p c x).2
  have m : vertices p c x=size (seed [])+30*w.length := by
    have e := Sharing.shared w
    unfold vertices
    omega
  unfold Optimum
  dsimp only
  rw [m]
  exact Sharing.minimum w

def Complete (q : Fin n) (T : Tape.TM n) (v y : Word) : Prop :=
  let a := tree (file q (Blocks.twin T)) v
  ∃ d k, TimeScale.Stamp q T v y d (k+66) ∧
    LastClock.Tail a (LinearBridge.literal y) k

theorem terminal (s : Program q T interpreter) (v y : Word) :
    y ∈ interpreter v ↔ Complete q T v y := by
  have b := TimeScale.input s v
  constructor
  · intro h
    obtain ⟨d,j,t⟩ := (b.2 y).mp h
    have step := (s.source v (LinearBridge.literal y)).mpr ⟨y,h,rfl⟩
    have law := Chain.bank (@Grid.initialQuestions) Chain.discharged
    obtain ⟨k,e,u⟩ := (LastClock.synchronized law q (Blocks.twin T) (Standard.input v)
      (s.decoded v).active t.validation (w:=LinearBridge.literal y)).mp step
    subst j
    exact ⟨d,k,t,u⟩
  · rintro ⟨d,k,t,_⟩
    exact (b.2 y).mpr ⟨d,k+66,t⟩

structure Run (q : Fin n) (T : Tape.TM n) (c : Code) (f : Word →. Word) (x : Word) : Prop where
  full : Accounted.Run q T c f x
  sharing : Optimum (file q (Blocks.twin T)) c x
  timing : ∀ y, y ∈ f x ↔ Complete q T (frame c x) y

theorem run (s : Program q T interpreter) (e : interpreter (frame c x) = f x) :
    Run q T c f x := by
  refine ⟨Accounted.atCode s e, optimum _ _ _,?_⟩
  rw [← e]
  exact terminal s _

theorem fixed :
    ∃ (n : Nat) (T : Tape.TM n) (q : Fin n) (d u : Code),
      let p := file q (Blocks.twin T)
      Program q T interpreter ∧ Primrec₂ (encodeAt p) ∧
      Transport.Interface p d ∧ Exchange.Bidirectional p u ∧
      (∀ c x, Index.number (frame c x)=c ∧ Index.rest (frame c x)=x ∧
        Run q T c (applyCode c) x) ∧
      ∀ f : Word →. Word, Partrec f ↔ ∃ c : Code, ∀ x, Run q T c f x := by
  obtain ⟨n,T,q,d,u,s,pr,iface,back,_,b⟩ := Accounted.fixed
  refine ⟨n,T,q,d,u,s,pr,iface,back,?_,?_⟩
  · intro c x
    exact ⟨(Index.recover c x).1,(Index.recover c x).2,run s (Index.evalAt c x)⟩
  intro f
  constructor
  · intro h
    obtain ⟨c,e⟩ := (Index.allPrograms f).mp h
    exact ⟨c,fun x => run s (e x)⟩
  · rintro ⟨c,h⟩
    exact (b f).mpr ⟨c,fun x => (h x).full⟩

end
#print axioms Fixed50.Resolved.optimum
#print axioms Fixed50.Resolved.terminal
#print axioms Fixed50.Resolved.run
#print axioms Fixed50.Resolved.fixed
end Fixed50.Resolved
