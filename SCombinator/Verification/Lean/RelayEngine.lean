import RelayDrive

namespace Relay.Engine
open Bare Bare.Tree Input Drive
open OutputGuard (T F)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
local infixl:71 " ⊛ " => Bare.Tree.app
def twice (x : Tree) := U (U x)
def t := Start.request
def s := ReadoutH.s
def d := ReadoutH.d
def e (x : Tree) := U (S ⊛ F ⊛ x)
def view (x y : Tree) := y ⊛ (t (U x) ⊛ y)
def plain := BinaryShell.firstArg
def rho (p z : Tree) := S ⊛ (s p ⊛ d S) ⊛ d z
def Y (q x : Tree) := Compile.save q ⊛ s x
def K (h y : Tree) := Orientation.W ⊛ twice h ⊛ s y
def bridge (x z : Tree) := s x ⊛ t z
def ret (y r : Tree) := s y ⊛ r

def slots (x y z p q h Q k : Tree) : Env
  | .x => x
  | .y => y
  | .z => z
  | .p => p
  | .q => q
  | .h => h
  | .Q => Q
  | .k => k
theorem full {x y z p q h Q k : Tree} (a : Big x) (b : Big y) (c : Big z) (r : Big p)
    (u : Big q) (i : Big h) (g : Big Q) (v : Big k) : Full (slots x y z p q h Q k) := by
  intro j
  cases j
  · exact a
  · exact b
  · exact c
  · exact r
  · exact u
  · exact i
  · exact g
  · exact v
theorem base : Big A := ⟨Well.aa,by simp [A,BinaryShell.A]⟩

theorem move0 {x p : Tree} (bx : Big x) (bp : Big p) :
    Moves 2 (I A [t (U p)] ⊛ t x) (A ⊛ plain p x) :=
  certified Table.ok0 rfl (full bx base base bp base base base base)
theorem move1 {x h k : Tree} (bx : Big x) (bh : Big h) (bk : Big k) :
    Moves 6 (I k [S,T,D3 h] ⊛ x) (k ⊛ cell h x) :=
  certified Table.ok1 rfl (full bx base base base base bh base bk)
theorem move2 {x : Tree} (bx : Big x) :
    Moves 3 (A ⊛ x) (x ⊛ t x) :=
  certified Table.ok2 rfl (full bx base base base base base base base)
theorem move3 {x : Tree} (bx : Big x) :
    Moves 25 (B ⊛ x) (x ⊛ d x) :=
  certified Table.ok3 rfl (full bx base base base base base base base)
theorem move4 {x : Tree} (bx : Big x) :
    Moves 22 (G ⊛ x) (x ⊛ e x) :=
  certified Table.ok4 rfl (full bx base base base base base base base)
theorem move5 {x y h : Tree} (bx : Big x) (hy : Big y) (bh : Big h) :
    Moves 3 (cell h x ⊛ y) (h ⊛ view x y) :=
  certified Table.ok5 rfl (full bx hy base base base bh base base)
theorem move6 {x y z : Tree} (bx : Big x) (hy : Big y) (bz : Big z) :
    Moves 7 (plain x y ⊛ t z) (x ⊛ t z) :=
  certified Table.ok6 rfl (full bx hy bz base base base base base)
theorem move7 {x y z : Tree} (bx : Big x) (hy : Big y) (bz : Big z) :
    Moves 9 (plain x y ⊛ d z) (y ⊛ d z) :=
  certified Table.ok7 rfl (full bx hy bz base base base base base)
theorem move8 {x y z : Tree} (bx : Big x) (hy : Big y) (bz : Big z) :
    Moves 8 (plain x y ⊛ e z) (y ⊛ e z) :=
  certified Table.ok8 rfl (full bx hy bz base base base base base)
theorem move9 {x y z : Tree} (bx : Big x) (hy : Big y) (bz : Big z) :
    Moves 9 (view x (t y) ⊛ t z) (x ⊛ t z) :=
  certified Table.ok9 rfl (full bx hy bz base base base base base)
theorem move10 {x y z p : Tree} (bx : Big x) (hy : Big y) (bz : Big z) (bp : Big p) :
    Moves 11 (view x (t y) ⊛ rho p z) (x ⊛ rho p z) :=
  certified Table.ok10 rfl (full bx hy bz bp base base base base)
theorem move11 {x y z : Tree} (bx : Big x) (hy : Big y) (bz : Big z) :
    Moves 11 (view x (t y) ⊛ d z) (y ⊛ d z) :=
  certified Table.ok11 rfl (full bx hy bz base base base base base)
theorem move12 {x y z : Tree} (bx : Big x) (hy : Big y) (bz : Big z) :
    Moves 10 (view x (t y) ⊛ e z) (y ⊛ e z) :=
  certified Table.ok12 rfl (full bx hy bz base base base base base)
theorem move13 {x y z : Tree} (bx : Big x) (hy : Big y) (bz : Big z) :
    Moves 7 (view x (d y) ⊛ t z) (y ⊛ t z) :=
  certified Table.ok13 rfl (full bx hy bz base base base base base)
theorem move14 {x y z p : Tree} (bx : Big x) (hy : Big y) (bz : Big z) (bp : Big p) :
    Moves 9 (view x (d y) ⊛ rho p z) (y ⊛ rho p z) :=
  certified Table.ok14 rfl (full bx hy bz bp base base base base)
theorem move15 {x y z : Tree} (bx : Big x) (hy : Big y) (bz : Big z) :
    Moves 18 (view x (d y) ⊛ d z) (x ⊛ d z) :=
  certified Table.ok15 rfl (full bx hy bz base base base base base)
theorem move16 {x y z : Tree} (bx : Big x) (hy : Big y) (bz : Big z) :
    Moves 17 (view x (d y) ⊛ e z) (x ⊛ e z) :=
  certified Table.ok16 rfl (full bx hy bz base base base base base)
theorem move17 {x y z : Tree} (bx : Big x) (hy : Big y) (bz : Big z) :
    Moves 6 (view x (e y) ⊛ t z) (y ⊛ t z) :=
  certified Table.ok17 rfl (full bx hy bz base base base base base)
theorem move18 {x y z p : Tree} (bx : Big x) (hy : Big y) (bz : Big z) (bp : Big p) :
    Moves 8 (view x (e y) ⊛ rho p z) (y ⊛ rho p z) :=
  certified Table.ok18 rfl (full bx hy bz bp base base base base)
theorem move19 {x y z : Tree} (bx : Big x) (hy : Big y) (bz : Big z) :
    Moves 15 (view x (e y) ⊛ d z) (y ⊛ d z) :=
  certified Table.ok19 rfl (full bx hy bz base base base base base)
theorem move20 {x y z : Tree} (bx : Big x) (hy : Big y) (bz : Big z) :
    Moves 13 (view x (e y) ⊛ e z) (y ⊛ e z) :=
  certified Table.ok20 rfl (full bx hy bz base base base base base)
theorem move21 {x z q : Tree} (bx : Big x) (bz : Big z) (bq : Big q) :
    Moves 12 (Y q x ⊛ d z) (x ⊛ d z) :=
  certified Table.ok21 rfl (full bx base bz base bq base base base)
theorem move22 {x z q : Tree} (bx : Big x) (bz : Big z) (bq : Big q) :
    Moves 11 (Y q x ⊛ e z) (x ⊛ e z) :=
  certified Table.ok22 rfl (full bx base bz base bq base base base)
theorem move23 {y z h : Tree} (hy : Big y) (bz : Big z) (bh : Big h) :
    Moves 12 (K h y ⊛ d z) (y ⊛ d z) :=
  certified Table.ok23 rfl (full base hy bz base base bh base base)
theorem move24 {y z h : Tree} (hy : Big y) (bz : Big z) (bh : Big h) :
    Moves 11 (K h y ⊛ e z) (y ⊛ e z) :=
  certified Table.ok24 rfl (full base hy bz base base bh base base)
theorem move25 {x y z : Tree} (bx : Big x) (hy : Big y) (bz : Big z) :
    Moves 9 (ret y (t x) ⊛ t z) (y ⊛ t z) :=
  certified Table.ok25 rfl (full bx hy bz base base base base base)
theorem move26 {x y z : Tree} (bx : Big x) (hy : Big y) (bz : Big z) :
    Moves 8 (ret y (t x) ⊛ d z) (y ⊛ d z) :=
  certified Table.ok26 rfl (full bx hy bz base base base base base)
theorem move27 {x y z : Tree} (bx : Big x) (hy : Big y) (bz : Big z) :
    Moves 7 (ret y (t x) ⊛ e z) (y ⊛ e z) :=
  certified Table.ok27 rfl (full bx hy bz base base base base base)
theorem move28 {x y z p : Tree} (bx : Big x) (hy : Big y) (bz : Big z) (bp : Big p) :
    Moves 16 (ret y (rho p x) ⊛ t z) (p ⊛ t z) :=
  certified Table.ok28 rfl (full bx hy bz bp base base base base)
theorem move29 {x y z p : Tree} (bx : Big x) (hy : Big y) (bz : Big z) (bp : Big p) :
    Moves 8 (ret y (rho p x) ⊛ d z) (y ⊛ d z) :=
  certified Table.ok29 rfl (full bx hy bz bp base base base base)
theorem move30 {x y z p : Tree} (bx : Big x) (hy : Big y) (bz : Big z) (bp : Big p) :
    Moves 7 (ret y (rho p x) ⊛ e z) (y ⊛ e z) :=
  certified Table.ok30 rfl (full bx hy bz bp base base base base)
theorem move31 {x q h Q : Tree} (bx : Big x) (bq : Big q) (bh : Big h) (bQ : Big Q) :
    Moves 10 (Compile.line Q h q ⊛ t x) (Q ⊛ K h (Y q x)) :=
  certified Table.ok31 rfl (full bx base base base bq bh bQ base)
theorem move32 {x p : Tree} (bx : Big x) (bp : Big p) :
    Moves 14 (Orientation.bottom p ⊛ d x) (x ⊛ rho p x) :=
  certified Table.ok32 rfl (full bx base base bp base base base base)
theorem move33 {y z h : Tree} (hy : Big y) (bz : Big z) (bh : Big h) :
    Moves 11 (K h y ⊛ t z) (h ⊛ ret y (t z)) :=
  certified Table.ok33 rfl (full base hy bz base base bh base base)
theorem move34 {y z p h : Tree} (hy : Big y) (bz : Big z) (bp : Big p) (bh : Big h) :
    Moves 13 (K h y ⊛ rho p z) (h ⊛ ret y (rho p z)) :=
  certified Table.ok34 rfl (full base hy bz bp base bh base base)
theorem move35 {x z q : Tree} (bx : Big x) (bz : Big z) (bq : Big q) :
    Moves 13 (Y q x ⊛ t z) (q ⊛ t (bridge x z)) :=
  certified Table.ok35 rfl (full bx base bz base bq base base base)
theorem move36 {x h : Tree} (bx : Big x) (bh : Big h) :
    Moves 1 (S ⊛ h ⊛ Lock.tag false ⊛ x) (h ⊛ x ⊛ (Lock.tag false ⊛ x)) :=
  certified Table.ok36 rfl (full bx base base base base bh base base)
theorem move37 {x h : Tree} (bx : Big x) (bh : Big h) :
    Moves 1 (S ⊛ h ⊛ Lock.tag true ⊛ x) (h ⊛ x ⊛ (Lock.tag true ⊛ x)) :=
  certified Table.ok37 rfl (full bx base base base base bh base base)
theorem move38 {x y z : Tree} (bx : Big x) (hy : Big y) (bz : Big z) :
    Moves 8 (bridge x z ⊛ d y) (x ⊛ d y) :=
  certified Table.ok38 rfl (full bx hy bz base base base base base)
theorem move39 {x y z : Tree} (bx : Big x) (hy : Big y) (bz : Big z) :
    Moves 7 (bridge x z ⊛ e y) (x ⊛ e y) :=
  certified Table.ok39 rfl (full bx hy bz base base base base base)
theorem move40 {x h k : Tree} (bx : Big x) (bh : Big h) (bk : Big k) :
    Moves 1 (S ⊛ h ⊛ k ⊛ x) (h ⊛ x ⊛ (k ⊛ x)) :=
  certified Table.ok40 rfl (full bx base base base base bh base bk)
theorem move41 {x k : Tree} (bx : Big x) (bk : Big k) :
    Moves 1 (S ⊛ k ⊛ T ⊛ x) (k ⊛ x) :=
  certified Table.ok41 rfl (full bx base base base base base base bk)
theorem move42 {x k : Tree} (bx : Big x) (bk : Big k) :
    Moves 2 (twice k ⊛ F ⊛ x) (k ⊛ (F ⊛ x)) :=
  certified Table.ok42 rfl (full bx base base base base base base bk)
theorem move43 {x y : Tree} (bx : Big x) (hy : Big y) :
    Moves 2 (F ⊛ x ⊛ y) (x ⊛ y) :=
  certified Table.ok43 rfl (full bx hy base base base base base base)

#print axioms Relay.Engine.move0
#print axioms Relay.Engine.move1
#print axioms Relay.Engine.move2
#print axioms Relay.Engine.move3
#print axioms Relay.Engine.move4
#print axioms Relay.Engine.move5
#print axioms Relay.Engine.move6
#print axioms Relay.Engine.move7
#print axioms Relay.Engine.move8
#print axioms Relay.Engine.move9
#print axioms Relay.Engine.move10
#print axioms Relay.Engine.move11
#print axioms Relay.Engine.move12
#print axioms Relay.Engine.move13
#print axioms Relay.Engine.move14
#print axioms Relay.Engine.move15
#print axioms Relay.Engine.move16
#print axioms Relay.Engine.move17
#print axioms Relay.Engine.move18
#print axioms Relay.Engine.move19
#print axioms Relay.Engine.move20
#print axioms Relay.Engine.move21
#print axioms Relay.Engine.move22
#print axioms Relay.Engine.move23
#print axioms Relay.Engine.move24
#print axioms Relay.Engine.move25
#print axioms Relay.Engine.move26
#print axioms Relay.Engine.move27
#print axioms Relay.Engine.move28
#print axioms Relay.Engine.move29
#print axioms Relay.Engine.move30
#print axioms Relay.Engine.move31
#print axioms Relay.Engine.move32
#print axioms Relay.Engine.move33
#print axioms Relay.Engine.move34
#print axioms Relay.Engine.move35
#print axioms Relay.Engine.move36
#print axioms Relay.Engine.move37
#print axioms Relay.Engine.move38
#print axioms Relay.Engine.move39
#print axioms Relay.Engine.move40
#print axioms Relay.Engine.move41
#print axioms Relay.Engine.move42
#print axioms Relay.Engine.move43
end Relay.Engine
