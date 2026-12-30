import RelayRoom
import RelayLadder

/- The two exact endpoints differ on at most one requested address.
   Soundness along the whole cone transfers this to each internal step. -/
namespace Relay.Report
open Bare Bare.Tree Free
open Blocks (Version)
open Search (Bits)
open Look (Label)
open Forest (seed observe Mask Request Includes)
open LeftmostH (Step)
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u w : Bits} {x y z a b : Tree} {i : Bool}
  {s r : Bits} {e : Label n} {P Q : Mask}
open Ladder (Add Series)
open Canopy (Shape Extends)
open Forest (has)
variable {l q : Shape}

def SameOff (n : Nat) (s : Bits) (x y : Tree) :=
  ∀ t, t≠s → observe n x t=observe n y t
def Small (n : Nat) (x y : Tree) := Step x y ∧ ∃ s, SameOff n s x y

theorem middle (h : Path (seed v p M w) x) (g : Path x y) (k : Path y z)
    (a : observe n x s=observe n z s) : observe n x s=observe n y s := by
  cases b : observe n x s with
  | none =>
    cases f : observe n y s with
    | none => rfl
    | some e =>
      rw [b,(sound (h.trans g) f).2 _ k] at a
      contradiction
  | some e => exact ((sound h b).2 y g).symm

theorem between (h : Path (seed v p M w) x) (f : SameOff n s x z)
    (g : Path x y) (k : Path y z) : SameOff n s x y ∧ SameOff n s y z := by
  have t : SameOff n s x y := fun _ j => middle h g k (f _ j)
  exact ⟨t,fun _ j => (t _ j).symm.trans (f _ j)⟩

theorem isolated (h : Room v p M w l x) (k : Add s l q) :
    ∃ z, Room v p M w q z ∧ Path x z ∧ SameOff n s x z := by
  obtain ⟨z,f,a⟩ := h.extend k.grow
  refine ⟨z,a,f,?_⟩
  intro t j
  rw [h.exactAt,a.exactAt,k.only t j]

inductive Sequence (n : Nat) : Tree → Tree → Prop where
  | nil (x : Tree) : Sequence n x x
  | more {x y z : Tree} : Small n x y → Sequence n y z → Sequence n x z

theorem Sequence.trans (g : Sequence n x y) (h : Sequence n y z) : Sequence n x z := by
  induction g with
  | nil => exact h
  | more a _ ih => exact .more a (ih h)

theorem limited (h : Path (seed v p M w) x) (g : Path x z) (f : SameOff n s x z) :
    Sequence n x z := by
  induction g with
  | nil => exact .nil _
  | more e g ih =>
    have step := Path.more e (.nil _)
    obtain ⟨a,b⟩ := between h f step g
    exact .more ⟨e,s,a⟩ (ih (h.trans step) b)

theorem series (h : Room v p M w l x) (g : Series l q) :
    ∃ y, Sequence n x y ∧ Room v p M w q y := by
  induction g generalizing x with
  | stay => exact ⟨_,.nil _,h⟩
  | step d =>
    obtain ⟨_,a,b,f⟩ := isolated h d
    exact ⟨_,limited h.path b f,a⟩
  | join _ _ i j =>
    obtain ⟨_,t,k⟩ := i h
    obtain ⟨_,e,q⟩ := j k
    exact ⟨_,t.trans e,q⟩

theorem Sequence.enumerate (h : Sequence n x y) :
    ∃ d : Nat, ∃ f : Nat → Tree, f 0=x ∧ (∀ j, j<d → Small n (f j) (f (j+1))) ∧ f d=y := by
  induction h with
  | nil => exact ⟨0,fun _ => _,rfl,by intro j l;omega,rfl⟩
  | @more x y z e _ ih =>
    obtain ⟨d,f,j,v,q⟩ := ih
    refine ⟨d+1,(fun t => match t with | 0 => x | i+1 => f i),rfl,?_,q⟩
    intro i p
    cases i with
    | zero => change Small n x (f 0);rw [j];exact e
    | succ i => exact v i (Nat.lt_of_succ_lt_succ p)

#print axioms Relay.Report.middle
#print axioms Relay.Report.between
#print axioms Relay.Report.isolated
#print axioms Relay.Report.limited
#print axioms Relay.Report.series
#print axioms Relay.Report.Sequence.enumerate
end Relay.Report
