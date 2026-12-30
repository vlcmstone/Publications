import RelayDrain

namespace Relay.Access
open Bare Bare.Tree Input Packets Rows
open Machine (Eval)
open Blocks (Version digit)
open Segment (Seg via)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {v : Version} {l r o : List Tree} {bit : Bool} {j : Nat} {s : State}
def payload (v : Version) (w : List Bool) (z : List Tree) := w.flatMap (digit v) ++ z
def changes (v : Version) (e : Edit) :=
  b (if e = .pop then 6 else 1) ++ [emitter v e]
def cost (p : Pc) (j : Nat) := rows.length + off p j
def address (p : Pc) (j : Nat) := b (cost p j) ++ [G]
def testAt (i : Row) := b (1 + rankOffset i.rank) ++ [G,B,B]
def Fetch (x w content : List Tree) :=
  ∀ (l : List Tree) {bit out}, Eval A l (A::content) bit out → Eval A (w++l) x bit out
def Port (v : Version) (x w : List Tree) (j : Nat) (bits : List Bool) :=
  ∃ z, Bottom.Empty (emptyLow j) z ∧ Fetch x w (payload v bits z)
def Store (v : Version) (s : State) (x : List Tree) :=
  ∀ j, j < 5 → Port v x (address s.pc j) j (slot s j)

def pushedWord (v : Version) : Edit → List Tree
  | .low => digit v false
  | .high => digit v true
  | _ => []
theorem echo (v : Version) (e : Edit) :
    Seg A [emitter v e] [] A [] (A :: pushedWord v e) := by
  cases e with
  | keep => exact via 3 (by constructor <;> rfl')
  | pop => exact via 3 (by constructor <;> rfl')
  | low =>
    cases v
    · exact via 103 (by constructor <;> rfl')
    · exact via 84 (by constructor <;> rfl')
  | high =>
    cases v
    · exact via 103 (by constructor <;> rfl')
    · exact via 104 (by constructor <;> rfl')

theorem emit (e : Edit) {w : List Bool} (k : legal e w = true)
    (h : Eval A l (A :: payload v (runEdit e w) r) bit o) :
    Eval A (changes v e ++ l) (A :: payload v w r) bit o := by
  cases e with
  | keep =>
    exact .left (.right (echo v .keep l (payload v w r) h))
  | low =>
    simp only [runEdit,payload,List.flatMap_cons,List.append_assoc] at h
    exact .left (.right (echo v .low l (payload v w r) h))
  | high =>
    simp only [runEdit,payload,List.flatMap_cons,List.append_assoc] at h
    exact .left (.right (echo v .high l (payload v w r) h))
  | pop =>
    cases w with
    | nil => contradiction
    | cons x w =>
      have q := echo v .pop l (payload v w r) h
      have g := Digits.skipDigit v x (emitter v .pop :: l) (payload v w r) q
      simp only [changes,ite_true,payload,List.flatMap_cons,List.append_assoc]
      exact .left (.right g)

theorem port {x a : List Tree} {w : List Bool} (h : Port v x a j w)
    (e : Edit) (k : legal e w = true) : Port v x (a ++ changes v e) j (runEdit e w) := by
  obtain ⟨z,t,g⟩ := h
  refine ⟨z,t,?_⟩
  intro l b o u
  rw [List.append_assoc]
  exact g _ (emit e k u)
theorem check {x a : List Tree} {i : Row} {w : List Bool} (h : Port v x a i.lane w) :
    Eval A (a ++ testAt i) x (test i.lane w i.rank) [] := by
  obtain ⟨z,u,p⟩ := h
  have g := Bottom.test v w u i.rank
  apply p
  rw [testAt,Nat.add_comm 1,b,List.replicate_succ]
  exact .left (.right g)
theorem forward {x a : List Tree} {w : List Bool} (h : Port v x a j w)
    {k l} (g : Seg A k l A a []) : Port v (l++x) k j w := by
  obtain ⟨z,b,f⟩ := h
  exact ⟨z,b,by intro t bit out p; exact g t x (f t p)⟩

theorem newSlot (i : Row) (e : Action) (s : State) (j : Nat) :
    slot (update i e s) j = runEdit (edit e j) (slot s j) := by
  match j with
  | 0 | 1 | 2 | 3 | k+4 => rfl
theorem legalSlot {e : Action} (g : allowed e s = true) (j : Nat) :
    legal (edit e j) (slot s j) = true := by
  simp only [allowed,Bool.and_eq_true_iff] at g
  match j with
  | 0 => exact g.1.1.1.1
  | 1 => exact g.1.1.1.2
  | 2 => exact g.1.1.2
  | 3 => exact g.1.2
  | k+4 => exact g.2

#print axioms Relay.Access.echo
#print axioms Relay.Access.emit
#print axioms Relay.Access.port
#print axioms Relay.Access.check
#print axioms Relay.Access.forward
#print axioms Relay.Access.newSlot
#print axioms Relay.Access.legalSlot
end Relay.Access
