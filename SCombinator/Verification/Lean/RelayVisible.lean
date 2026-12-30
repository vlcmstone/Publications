import RelayDomain
import RelaySeparation
import RelayCanopy
import RelayReading

/- One observer for both versions, fixed before the table. The first
   projection selects the template, never a transition. A Form witnesses
   a particular prepared endpoint; it is not every free descendant. -/
namespace Relay.Forest
open Bare Bare.Tree Service Canopy
open Contract (chain)
open Look (Hinge spot walk arms scan)
open Blocks (Version)
open Search (Bits)
open LeftmostH (ar)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u : Bits} {ids : List Nat} {x y a b : Tree} {i : Bool} {l r : Shape}

variable {P Q : Mask} {w : Bits}

def observe (n : Nat) (x : Tree) (s : Bits) : Option (Look.Label n) :=
  match Separation.readRaw x with
  | none => none
  | some (v,_,_) => Look.read v n x s

def seed (v : Version) (p : Fin n) (M : ROM.Machine n) (w : Bits) :=
  Compile.machine v (Cycle.image p M (Blocks.trailer p)) w

def Form (v : Version) (p : Fin n) (M : ROM.Machine n) (w : Bits) (P : Mask) (x : Tree) :=
  Free.Path (seed v p M w) x ∧
  ∃ l r, has (.fork l r)=P ∧ Root v p M (Blocks.trailer p) w l r x

theorem reach (v : Version) (p : Fin n) (M : ROM.Machine n) (w : Bits) (g : Request P) :
    ∃ x, Form v p M w P x := by
  obtain ⟨l,r,h⟩ := shapes g
  obtain ⟨_,f,k⟩ := realize (certified v) p M (Blocks.trailer p) w l r
  exact ⟨_,f,l,r,h,k⟩

theorem larger (h : Form v p M w P x) (g : Request Q) (inc : Includes P Q) :
    ∃ y, Free.Path x y ∧ Form v p M w Q y := by
  obtain ⟨a,l,r,rfl,f⟩ := h
  obtain ⟨l',r',rfl⟩ := shapes g
  have d := inclusion inc
  cases d with
  | fork i j =>
    obtain ⟨_,t,k⟩ := Forest.extend (certified v) i j f
    exact ⟨_,t,a.trans t,_,_,rfl,k⟩

theorem exactAt (h : Form v p M w P x) (s : Bits) :
    observe n x s=(bif P s then source M s (Contract.input p w) else none) := by
  obtain ⟨f,l,r,rfl,k⟩ := h
  have h := Separation.physical v p M w f
  have b := Extract.physical v p M w x f
  unfold observe
  rw [h,← restrict]
  change Look.read v n x s=_
  unfold Look.read
  rw [b]
  simp only [dite_eq_left p.isLt]
  obtain ⟨y,rfl,d⟩ := k
  have j := correct d (by simp) s
  cases s with
  | nil => rfl
  | cons i t => rw [Look.walk,Look.unwrap]; rw [Look.walk] at j; exact j

theorem finite (v : Version) (p : Fin n) (M : ROM.Machine n) (w : Bits) (g : Request P) :
    ∃ x, Free.Path (seed v p M w) x ∧
      (∀ s, observe n x s=(bif P s then source M s (Contract.input p w) else none)) ∧
      (∀ Q, Request Q → Includes P Q → ∃ y, Free.Path x y ∧ Form v p M w Q y ∧
        ∀ s, observe n y s=(bif Q s then source M s (Contract.input p w) else none)) := by
  obtain ⟨x,h⟩ := reach v p M w g
  refine ⟨_,h.1,exactAt h,?_⟩
  intro Q k inc
  obtain ⟨_,f,j⟩ := larger h k inc
  exact ⟨_,f,j,exactAt j⟩

theorem preserved (h : Form v p M w P x) (k : Form v p M w Q y) (inc : Includes P Q)
    {s : Bits} {z : Look.Label n} (f : observe n x s=some z) : observe n y s=some z := by
  rw [exactAt h] at f
  rw [exactAt k]
  cases a : P s
  · rw [a] at f; contradiction
  · rw [inc s a]; rw [a] at f; exact f

#print axioms Relay.Forest.reach
#print axioms Relay.Forest.larger
#print axioms Relay.Forest.exactAt
#print axioms Relay.Forest.finite
#print axioms Relay.Forest.preserved
end Relay.Forest
