import RelayPace

namespace Relay.Taps
open Bare Bare.Tree Compile Engine Envelope Ordinary Pace
open Arcs (Covered encoding par)
open Language (count cues)
open Witness (bits)
open Blocks (Version)
open Rows (State Row rows)
set_option maxHeartbeats 2600000
set_option maxRecDepth 12288

namespace Model
open Table (a T)
local infixl:71 " △ " => Form.pair []
def src (n : Nat) :=
  (probeBits n).foldr (fun b u => bif b then Table.twice u △ Table.F else a △ u △ T) Table.A
def inp := Table.K Table.A (Table.Y Table.q Table.x)
def carried (n : Nat) :=
  (probeBits n).foldl (fun u b => bif b then Table.F △ u else u) inp
def dest (n : Nat) := Table.q △ Table.t (Table.bridge Table.x (Table.bridge (Table.Y Table.q Table.x) (carried n)))
def short : Rule := ⟨src 2 △ inp,dest 2,66,30,.call⟩
def long : Rule := ⟨src 3 △ inp,dest 3,70,32,.call⟩
theorem okS : RuleValid short := by rfl'
theorem okL : RuleValid long := by rfl'
theorem cS : Covered 8 7 2 short := by
  intro x y z p q h Q k
  cases x <;> cases q <;> rfl'
theorem cL : Covered 8 7 3 long := by
  intro x y z p q h Q k
  cases x <;> cases q <;> rfl'
end Model

theorem billed {n c : Nat} {r : Rule} (a : n=2 ∨ n=3)
    (h : c < 3) (cov : Covered 8 7 n r) (g : RuleValid r)
    (len : r.steps = (if n=2 then 66 else 70)) (v : Env) :
    Span 8 7 (erase v r.input) (erase v r.output) c (count c n) (bill c n) 1 := by
  intro l
  obtain ⟨d,r',z,j,e⟩ := Arcs.execution g v l
  have t : (bits d).length=d.length := by simp [bits]
  have m := exactCues a h (t.trans (j.trans len))
  obtain ⟨b,w,k⟩ := m
  refine ⟨d,r',_,z,b.trans t,?_,?_,w,k⟩
  · rw [j,len]; split <;> decide
  · exact arc (s:=8) (7,n,bits d) (by omega) (old (by rw [e]; exact cov.edge _))

local infixl:71 " ⊛ " => Bare.Tree.app
def remnant (z q : Tree) (n : Nat) :=
  (probeBits n).foldl (fun u b => bif b then OutputGuard.F ⊛ u else u) (K Input.A (Y q z))
def tail (z q : Tree) (n : Nat) := bridge (Y q z) (remnant z q n)
theorem charge (z q : Tree) {n c : Nat} (a : n=2 ∨ n=3) (h : c < 3) :
    Span 8 7 (probe (probeBits n) ⊛ K Input.A (Y q z))
      (q ⊛ t (bridge z (tail z q n))) c (count c n) (bill c n) 1 := by
  rcases a with rfl|rfl
  · exact billed (.inl rfl) h Model.cS Model.okS rfl (slots z S S S q S S S)
  · exact billed (.inr rfl) h Model.cL Model.okL rfl (slots z S S S q S S S)

def valid (i : Row) : Bool :=
  if i.probe = 0 then true else decide (i.probe = 2 ∨ i.probe = 3) &&
    i.edges.isEmpty && i.note.isNone && decide (i.tag ∉ marks)
theorem checked : rows.all valid = true := by decide
theorem probeRow {v : Version} {u : State} {i : Row} {z : Tree}
    {rest : List Row} {c : Nat} (m : i ∈ rows) (a : i.probe ≠ 0) (h : c < 3)
    (mem : Mem v u z) :
    ∃ z', Mem v u z' ∧ Span 7 7 (body v (i::rest) z) (body v rest z')
      c (count c i.probe) (bill c i.probe) 1 := by
  have e := List.all_eq_true.mp checked i m
  simp only [valid,a,ite_false,Bool.and_eq_true_iff,decide_eq_true_eq] at e
  obtain ⟨⟨⟨b,j⟩,f⟩,g⟩ := e
  have d : i.edges = [] := by
    cases k : i.edges with
    | nil => rfl
    | cons => rw [k] at j; contradiction
  have w : i.note = none := by
    cases k : i.note with
    | none => rfl
    | some => rw [k] at f; contradiction
  have eq : stamp i (pen v i) = Input.A := by simp [stamp,pen,d,w,g]
  let q := program v rest
  refine ⟨_,renew mem (tail z q i.probe),?_⟩
  rw [body,program,question,ite_eq_right a,eq]
  exact Span.before (Transit.p31_7_8 z q Input.A _) (by omega) (charge z q b h)

#print axioms Relay.Taps.Model.okS
#print axioms Relay.Taps.Model.okL
#print axioms Relay.Taps.Model.cS
#print axioms Relay.Taps.Model.cL
#print axioms Relay.Taps.billed
#print axioms Relay.Taps.charge
#print axioms Relay.Taps.checked
#print axioms Relay.Taps.probeRow
end Relay.Taps
