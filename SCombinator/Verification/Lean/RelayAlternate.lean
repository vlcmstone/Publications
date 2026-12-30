import RelayGrid
import RelayBifurcate

/- The operational row is still fork. The record high names the fields of
   its second writer for the existing list checker. No change of program. -/
namespace Relay.Alternate
open Bare Bare.Tree Compile Bank _root_.Relay.Grid
open Bifurcate (fork choice)
open Rows (Row)
open Blocks (Version)
open Invoice (render parse run)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def high : Row := {fork with edges := [choice true]}
def endRow (b : Bool) : Row := bif b then high else fork
theorem command (v : Version) (b : Bool) :
    Ledger.selected v (endRow b) = Packets.writer v .fork (choice b) := by
  cases b <;> rfl
theorem actual (v : Version) : pen v fork =
    app (app S (Ledger.selected v fork)) (Ledger.selected v high) := rfl
theorem active (s : Rows.State) (b : Bool) :
    Rows.enabled (endRow b) s = Rows.enabled fork s := by cases b <;> rfl
theorem legal (s : Rows.State) (b : Bool) :
    Rows.allowed (choice b) s = true := by cases b <;> rfl
theorem results (s : Rows.State) (b : Bool) :
    Rows.update (endRow b) (choice b) s =
      ⟨.dec,s.y,s.r,s.l,b::s.q,s.x,s.out⟩ := by cases b <;> rfl
theorem separate (s : Rows.State) :
    Rows.update fork (choice false) s ≠ Rows.update high (choice true) s := by
  intro e
  have g : false :: s.q = true :: s.q := congrArg Rows.State.q e
  cases g

def Bill (v : Version) (rates : List Nat) :=
  Grid.All (laneTest v high (choice true) rates) 5 ∧
  Grid.All (query .dec (addition v high) (writes v high (choice true)) (rates.drop 5)) 47
def Ticket (v : Version) (n : Nat) :=
  let p := Ledger.selected v high
  render (parse p) = p ∧ run n (parse p) [] [] = some (addition v high)
def Valid (v : Version) :=
  Machine.Eval (Ledger.selected v high) [] [] false (addition v high) ∧
  Layers.Layer v high (choice true)
theorem redeem (v : Version) (n : Nat) (rates : List Nat)
    (w : Ticket v n) (k : Bill v rates) : Valid v := by
  have g := Invoice.sound w.2
  rw [w.1] at g
  refine ⟨g,?_⟩
  unfold Layers.Layer
  rw [← target]
  exact ⟨fun j t => Boundary.cut (atIndex k.1 j t),questions k.2⟩

#print axioms Relay.Alternate.command
#print axioms Relay.Alternate.actual
#print axioms Relay.Alternate.active
#print axioms Relay.Alternate.legal
#print axioms Relay.Alternate.results
#print axioms Relay.Alternate.separate
#print axioms Relay.Alternate.redeem
end Relay.Alternate
