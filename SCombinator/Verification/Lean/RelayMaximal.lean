import RelayInnerSeed

/- Standalone presentation for Bare.Tree, with Free.Path as reflexive
   transitive closure. The normality test is proved equivalent to having
   no single contraction. Different occurrences need not share choices. -/
namespace Relay.InnerAudit
open Bare Bare.Tree Free
open LeftmostH (Step ar)
open BeaconInner (rounds Busy infinite moving)
open Inner (pi)
open Blocks (Version)
open Placement (Initial)
open Fibre (Blank)
open _root_.Relay.Preserve (Rigid)
open Search (Bits)
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {v : Version} {x y z a b d t : Tree} {i j : Nat}

open LeftmostH (root rootStep)

def clean : Tree → Bool
  | S => true
  | app a b => (root (app a b)).isNone && clean a && clean b

theorem clean_iff : clean x=true ↔ pi x=none := by
  induction x with
  | S => simp [clean,pi]
  | app a b ih jh =>
    simp only [clean,Bool.and_eq_true,ih,jh,pi]
    cases pi a <;> cases pi b <;> simp

theorem inactive : clean x=true ↔ ∀ t, ¬Step x t := by
  constructor
  · intro h _ f
    exact moving f (clean_iff.mp h)
  · intro h
    induction x with
    | S => rfl
    | app a b ih jh =>
      have u := ih (fun _ f => h _ (.left b f))
      have d := jh (fun _ f => h _ (.right a f))
      cases r : root (app a b) with
      | none => simp [clean,r,u,d]
      | some z => exact (h _ (rootStep r)).elim

inductive Wave : Tree → Tree → Prop where
  | atom : Wave S S
  | atRoot {f c : Tree} : root f=some c → Wave f c
  | descend {a b d t : Tree} : Wave a d → Wave b t →
      (clean a=true → clean b=true → root (app a b)=none) →
      Wave (app a b) (app d t)

theorem Wave.path (e : Wave x y) : Path x y := by
  induction e with
  | atom => exact .nil _
  | atRoot h => exact .more (rootStep h) (.nil _)
  | descend _ _ _ l r => exact l.pair r

def Maximal (f : Tree → Tree) :=
  f S=S ∧ ∀ a b, root (app a b)=some (f (app a b)) ∨
    (f (app a b)=app (f a) (f b) ∧ (clean a=true → clean b=true → root (app a b)=none))

theorem innermost : Maximal Inner.round := by
  refine ⟨rfl,?_⟩
  intro a b
  unfold Inner.round
  rw [pi]
  simp only [clean_iff]
  cases pi a with
  | none =>
    cases pi b with
    | none =>
      cases root (app a b) with
      | none => exact .inr ⟨rfl,fun _ _ => rfl⟩
      | some => exact .inl rfl
    | some => exact .inr ⟨rfl,by simp⟩
  | some => cases pi b <;> exact .inr ⟨rfl,by simp⟩

theorem Maximal.wave {f : Tree → Tree} (h : Maximal f) (x : Tree) : Wave x (f x) := by
  induction x with
  | S => rw [h.1];exact .atom
  | app a b i j =>
    rcases h.2 a b with k|⟨k,t⟩
    · exact .atRoot k
    · rw [k]; exact .descend i j t

/-- Count only maximal waves. All intervening paths may be empty. -/
inductive Through : Nat → Tree → Tree → Prop where
  | initial {x y : Tree} : Path x y → Through 0 x y
  | add {n : Nat} {x y z t : Tree} :
      Through n x y → Wave y z → Path z t → Through (n+1) x t

theorem Through.path (h : Through i x y) : Path x y := by
  induction h with
  | initial f => exact f
  | add _ g j ih => exact ih.trans (g.path.trans j)

theorem count (x : Tree) (i : Nat) : Through i x (rounds x i) := by
  induction i with
  | zero => exact .initial (.nil _)
  | succ i ih => exact .add ih (innermost.wave _) (.nil _)

theorem counter (v : Version) (r w : Bits) (i : Nat) :
    ∃ y, Through i (Compile.machine v r w) y ∧
      ¬Beacon.On y ∧ (∃ z, Step y z) ∧ Plain y ∧
      ∀ z, Early.Seek y z → Look.arms (Look.scan z).2=none := by
  have g := count (Compile.machine v r w) i
  have q := noTag v r w i
  obtain ⟨u,t⟩ := avoids v r w i
  refine ⟨_,g,u,?_,q,?_⟩
  · by_contra f
    apply t
    rw [← clean_iff,inactive]
    exact fun _ j => f ⟨_,j⟩
  · intro z f
    exact q.refuse (v:=v) ⟨Markers.Guard.physical v _ _ g.path,
      Birth.map (Origin.physical v _ _ g.path) (fun _ _ _ => trivial)⟩ f

#print axioms Relay.InnerAudit.inactive
#print axioms Relay.InnerAudit.innermost
#print axioms Relay.InnerAudit.Maximal.wave
#print axioms Relay.InnerAudit.Through.path
#print axioms Relay.InnerAudit.count
#print axioms Relay.InnerAudit.counter
end Relay.InnerAudit
