import RelayInverseOps
import RelayDirectRead

/- Recognize the actual stopping test and the distinction between closed
   and open cuts. A flag under two or fewer fields does not qualify. -/
namespace Relay.Inverse
open Bare Bare.Tree
open LeftmostH (ar)
open Look (scan arms)
open ShapeCode (clip)
open Question (signal)
open Column (Observer fold product both)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure Gate where
  tag : Tree
  arity : Nat
  on : Bool
  cut : Bool
  opened : Bool

def gate (t : Tree) : Gate :=
  ⟨clip ShapeCode.limit t,min 4 (ar t),signal t,(scan t).2.isSome,(arms (scan t).2).isSome⟩

def combine (l r : Gate) : Gate :=
  let fires := decide (Markers.note r.tag=some 8)
  ⟨ShapeCode.join l.tag r.tag,min 4 (l.arity+1),
   l.on || (decide (2≤l.arity) && decide (r.tag=Beacon.flag)),
   fires || l.cut, if fires then decide (4≤l.arity) else l.opened⟩

theorem opens (x : Tree) :
    decide (4≤ar x)=(arms (some x)).isSome := by
  cases x with
  | S => rfl
  | app a b =>
    have h : 4≤ar (app a b) ↔ 3≤ar a := by rw [ar];omega
    simp only [h,arms]
    split <;> simp_all

theorem combineOK (x y : Tree) : combine (gate x) (gate y)=gate (app x y) := by
  have len : min 4 (min 4 (ar x)+1)=min 4 (ar x+1) := by omega
  have o := DirectRead.onJoin x y
  simp at o
  simp only [combine,gate,ShapeCode.sameLetter,ShapeCode.pair,ar,len,scan]
  cases h : Markers.note y with
  | none => simp;exact o
  | some i =>
    by_cases k : i=8
    · subst i
      simp
      exact ⟨o,opens x⟩
    · simp [k];exact o

theorem gateFold (x : Tree) : fold (gate S) combine x=gate x := by
  induction x with
  | S => rfl
  | app a b l r => rw [fold,l,r,combineOK]

def universeGate :=
  let bits := [true,false]
  product (fun a (z : Nat × Bool × Bool × Bool) => Gate.mk a z.1 z.2.1 z.2.2.1 z.2.2.2)
    (Column.shapes ShapeCode.limit)
    (product Prod.mk (List.range 5) (product Prod.mk bits (product Prod.mk bits bits)))

theorem guardRegular : Regular gate := by
  have b (x : Bool) : x∈[true,false] := by cases x <;> simp
  have r (x : Tree) : min 4 (ar x) ∈ List.range 5 := List.mem_range.mpr (by omega)
  let d : Observer Gate :=
    ⟨gate S,combine,universeGate,by
      intro t
      rw [gateFold]
      exact both (fun a (z : Nat × Bool × Bool × Bool) => Gate.mk a z.1 z.2.1 z.2.2.1 z.2.2.2)
        (Column.shape ShapeCode.limit t) (both Prod.mk (r t) (both Prod.mk (b (signal t))
          (both Prod.mk (b (scan t).2.isSome) (b (arms (scan t).2).isSome))))⟩
  exact ⟨_,d,id,gateFold⟩

def proceed (t : Tree) := decide ((scan t).2=none ∧ Beacon.flag ∉ (args t []).drop 2)

theorem proceedRegular : Regular proceed := by
  apply (guardRegular.map (fun x => !x.cut && !x.on)).change
  intro t
  cases e : (scan t).2 <;> simp [gate,proceed,e,signal]

#print axioms Relay.Inverse.opens
#print axioms Relay.Inverse.combineOK
#print axioms Relay.Inverse.guardRegular
#print axioms Relay.Inverse.proceedRegular
end Relay.Inverse
