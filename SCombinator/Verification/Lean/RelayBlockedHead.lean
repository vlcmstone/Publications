import RelayOriginal

/- Innermost waves leave certain applications intact forever. In
   particular a blocked parent still develops both of its operands. -/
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

theorem steps (x : Tree) (i : Nat) : Path x (rounds x i) := by
  induction i with
  | zero => exact .nil _
  | succ i ih => exact ih.trans (Inner.realize _)

def Blocked (x : Tree) := ar x < 2 ∨ Busy x

theorem Blocked.more (h : Blocked x) : Blocked (Inner.round x) := by
  rcases h with k|k
  · exact .inl (Inner.low (Inner.realize _) k)
  · exact .inr (infinite k).2

theorem Blocked.round (h : Blocked x) (y : Tree) :
    Inner.round (app x y)=app (Inner.round x) (Inner.round y) := by
  unfold Inner.round
  rw [pi]
  cases f : pi x with
  | some a => cases pi y <;> rfl
  | none =>
    rcases h with k|k
    · cases pi y with
      | some => rfl
      | none =>
        cases x with
        | S => rfl
        | app l r =>
          cases l with
          | S => rfl
          | app => simp [ar] at k; omega
    · exact ((infinite k).1 f).elim

theorem Blocked.rounds (h : Blocked x) (y : Tree) (n : Nat) :
    BeaconInner.rounds (app x y) n=app (BeaconInner.rounds x n) (BeaconInner.rounds y n) := by
  have b : ∀ i, Blocked (BeaconInner.rounds x i) := by
    intro i
    induction i with
    | zero => exact h
    | succ i ih => exact ih.more
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [BeaconInner.rounds,ih,(b n).round]
    rfl

inductive Protected : Tree → Prop where
  | fixed {x : Tree} : Rigid x → Protected x
  | neutral {x : Tree} : Blank x → Protected x
  | pair {x y : Tree} : Blocked x → Protected x → Protected y → Protected (app x y)

def Plain : Tree → Prop
  | S => True
  | app a b => Markers.plain (app a b) ∧ Plain a ∧ Plain b

theorem origin (h : Initial v x) : Plain x := by
  induction x with
  | S => trivial
  | app a b i j => exact ⟨SignalPath.plain h,i h.1,j h.2.1⟩

theorem zero (h : Blank x) : Plain x := by
  induction x with
  | S => trivial
  | app a b i j => exact ⟨h.plain,i h.1,j h.2.1⟩

theorem Protected.safe (s : Protected x) (g : Markers.safe x) (h : Initial v x) (n : Nat) :
    Plain (rounds x n) := by
  induction s with
  | fixed e => rw [e _ (steps _ _)];exact origin h
  | neutral b => exact zero (Fibre.inert g b (steps _ _))
  | pair f _ _ i j =>
    have p := Markers.forever (steps _ n) g (SignalPath.plain h)
    rw [f.rounds] at p ⊢
    exact ⟨p,i g.1 h.1,j g.2.1 h.2.1⟩

theorem Plain.scan (g : Plain x) : Look.scan x=([],none) := by
  induction x with
  | S => rfl
  | app a b i _ =>
    have q : ∀ y, Plain y → Markers.plain y := by
      intro y h
      cases y
      · trivial
      · exact h.1
    rw [Look.clear _ (q b g.2.2)]
    exact i g.2.1

theorem Plain.absent (g : Plain x) (u : Early.Has (app a t) x) :
    Markers.note t≠some 8 := by
  induction x with
  | S => contradiction
  | app a b i j =>
    rw [Early.Has] at u
    rcases u with h|h|h
    · cases h
      have q : ∀ y, Plain y → Markers.plain y := by
        intro y h
        cases y
        · trivial
        · exact h.1
      rw [Markers.none (fun j => Markers.ignore j (q _ g.2.2))]
      simp
    · exact i g.2.1 h
    · exact j g.2.2 h

theorem Plain.refuse (g : Plain x) (k : Early.Kept v x) (h : Early.Seek x y) :
    Look.arms (Look.scan y).2=none := by
  cases t : Look.arms (Look.scan y).2 with
  | none => rfl
  | some p =>
    obtain ⟨a,b⟩ := p
    obtain ⟨_,i,j⟩ := h.original k t
    exact (g.absent j i).elim

#print axioms Relay.InnerAudit.Blocked.rounds
#print axioms Relay.InnerAudit.Protected.safe
#print axioms Relay.InnerAudit.Plain.scan
#print axioms Relay.InnerAudit.Plain.refuse
end Relay.InnerAudit
