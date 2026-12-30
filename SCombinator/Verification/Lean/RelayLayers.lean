import RelayAccess

/- Factor an unbounded history into local certificates for one finite
   addition, one finite header and the variable-length bootstrap. -/
namespace Relay.Layers
open Bare Bare.Tree Input Rows Bank Access
open Blocks (Version)
open Segment (Seg)
open Machine (Eval)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {v : Version} {s : State} {x w : List Tree} {i : Row} {e : Action}
def Questions (p : Pc) (w : List Tree) (ask : Nat → List Tree) :=
  ∀ {a : List Row} {i : Row} {l : List Row}, rows = a ++ i::l → i.probe = 0 →
    let f := Compile.question i (Compile.address l)
    if i.pc = p then Seg f [] w A (ask i.lane ++ testAt i) []
    else ∃ r, Eval f [] w false r
def next (v : Version) (i : Row) (e : Action) (j : Nat) :=
  address i.pc j ++ changes v (edit e j)
def Layer (v : Version) (i : Row) (e : Action) :=
  (∀ j, j < 5 → Seg A (address e.dest j) (addition v i) A (next v i e j) []) ∧
  Questions e.dest (addition v i) (next v i e)
def Finite (v : Version) :=
  ∀ i ∈ rows, ∀ e es, i.edges = e::es → Layer v i e

def Correct (s : State) (x : List Tree) :=
  ∀ {a : List Row} {i : Row} {l : List Row}, rows = a ++ i::l → i.probe = 0 →
    ∃ r, Eval (Compile.question i (Compile.address l)) [] x (enabled i s) r
def Initial (v : Version) := ∀ r w,
  let u := Local.initial r w
  Store v u (Compile.data v r w) ∧ Correct u (Compile.data v r w)

theorem bound {a l : List Row} (d : rows = a ++ i::l) : i.lane < 5 := by
  have b := List.all_eq_true.mp Rows.check.2.1 i (by rw [d]; simp)
  simp only [Rows.sound,Bool.and_eq_true_iff,decide_eq_true_eq] at b
  exact b.1.1.1

theorem verify {ask} (h : Questions s.pc w ask)
    (g : ∀ j, j < 5 → Port v x (ask j) j (slot s j)) : Correct s (w++x) := by
  intro a i l d q
  have law := h d q
  dsimp only at law
  by_cases f : i.pc = s.pc
  · rw [ite_eq_left f] at law
    have read := Access.check (i:=i) (g i.lane (bound d))
    have fin : Eval A ((ask i.lane ++ testAt i) ++ []) ([]++x)
        (test i.lane (slot s i.lane) i.rank) [] := by simpa using read
    refine ⟨[],?_⟩
    rw [show enabled i s = test i.lane (slot s i.lane) i.rank by simp [enabled,q,f]]
    exact law [] x fin
  · rw [ite_eq_right f] at law
    obtain ⟨r,k⟩ := law
    rw [show enabled i s = false by simp [enabled,f]]
    exact ⟨r++x,Machine.frame k x⟩

theorem updated (g : Store v s x) (h : enabled i s = true) (d : allowed e s = true) :
    ∀ j, j < 5 → Port v x (next v i e j) j (slot (update i e s) j) := by
  intro j u
  rw [newSlot,next,(Rows.guard h).1]
  exact port (g j u) _ (legalSlot d j)
theorem propagate (g : Store v s x) (h : enabled i s = true) (d : allowed e s = true)
    (law : Layer v i e) :
    Store v (update i e s) (addition v i ++ x) ∧ Correct (update i e s) (addition v i ++ x) := by
  have k := updated g h d
  exact ⟨fun j u => Access.forward (k j u) (law.1 j u),verify law.2 k⟩
theorem history (a : Initial v) (f : Finite v) (k : History v s x) :
    Store v s x ∧ Correct s x := by
  induction k with
  | init r w => exact a r w
  | write _ u h e d ih => exact propagate ih.1 h d (f _ u _ _ e)
theorem reads (a : Initial v) (f : Finite v) : Reads v :=
  fun h => (history a f h).2

#print axioms Relay.Layers.verify
#print axioms Relay.Layers.updated
#print axioms Relay.Layers.propagate
#print axioms Relay.Layers.history
#print axioms Relay.Layers.reads
end Relay.Layers
