import RelayUnopened

/- Specialize the closed-step proof at each call site used by the
   physical evaluator. The three exceptional stamps are handled separately. -/
namespace Relay.Veil
open Debris (Params Cargo fill)
open Bare Bare.Tree Input Growth Contract
open Drive (Big)
open Engine (t s d e view plain rho Y K bridge ret twice slots)
open OutputGuard (T F)
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {x y z p q h Q k : Tree} {n m : Nat}

theorem move1 {x h k : Tree} (bx : Cargo x) (bh : Big h) (bk : Big k) :
    Moves 6 (I k [S,T,D3 h] ⊛ x) (k ⊛ cell h x) :=
  certified Table.ok1 (Debris.tested 1 rfl) (fill bx Debris.basic Debris.basic Engine.base Engine.base bh Engine.base bk) (tested 1 rfl rfl)
theorem move2 {x : Tree} (bx : Cargo x) :
    Moves 3 (A ⊛ x) (x ⊛ t x) :=
  certified Table.ok2 (Debris.tested 2 rfl) (fill bx Debris.basic Debris.basic Engine.base Engine.base Engine.base Engine.base Engine.base) (tested 2 rfl rfl)
theorem move3 {x : Tree} (bx : Cargo x) :
    Moves 25 (B ⊛ x) (x ⊛ d x) :=
  certified Table.ok3 (Debris.tested 3 rfl) (fill bx Debris.basic Debris.basic Engine.base Engine.base Engine.base Engine.base Engine.base) (tested 3 rfl rfl)
theorem move4 {x : Tree} (bx : Cargo x) :
    Moves 22 (G ⊛ x) (x ⊛ e x) :=
  certified Table.ok4 (Debris.tested 4 rfl) (fill bx Debris.basic Debris.basic Engine.base Engine.base Engine.base Engine.base Engine.base) (tested 4 rfl rfl)
theorem move5 {x y h : Tree} (bx : Cargo x) (hy : Cargo y) (bh : Big h) :
    Moves 3 (cell h x ⊛ y) (h ⊛ view x y) :=
  certified Table.ok5 (Debris.tested 5 rfl) (fill bx hy Debris.basic Engine.base Engine.base bh Engine.base Engine.base) (tested 5 rfl rfl)
theorem move7 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 9 (plain x y ⊛ d z) (y ⊛ d z) :=
  certified Table.ok7 (Debris.tested 7 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base) (tested 7 rfl rfl)
theorem move8 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 8 (plain x y ⊛ e z) (y ⊛ e z) :=
  certified Table.ok8 (Debris.tested 8 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base) (tested 8 rfl rfl)
theorem move9 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 9 (view x (t y) ⊛ t z) (x ⊛ t z) :=
  certified Table.ok9 (Debris.tested 9 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base) (tested 9 rfl rfl)
theorem move10 {x y z p : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) (bp : Big p) :
    Moves 11 (view x (t y) ⊛ rho p z) (x ⊛ rho p z) :=
  certified Table.ok10 (Debris.tested 10 rfl) (fill bx hy bz bp Engine.base Engine.base Engine.base Engine.base) (tested 10 rfl rfl)
theorem move11 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 11 (view x (t y) ⊛ d z) (y ⊛ d z) :=
  certified Table.ok11 (Debris.tested 11 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base) (tested 11 rfl rfl)
theorem move12 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 10 (view x (t y) ⊛ e z) (y ⊛ e z) :=
  certified Table.ok12 (Debris.tested 12 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base) (tested 12 rfl rfl)
theorem move13 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 7 (view x (d y) ⊛ t z) (y ⊛ t z) :=
  certified Table.ok13 (Debris.tested 13 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base) (tested 13 rfl rfl)
theorem move14 {x y z p : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) (bp : Big p) :
    Moves 9 (view x (d y) ⊛ rho p z) (y ⊛ rho p z) :=
  certified Table.ok14 (Debris.tested 14 rfl) (fill bx hy bz bp Engine.base Engine.base Engine.base Engine.base) (tested 14 rfl rfl)
theorem move15 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 18 (view x (d y) ⊛ d z) (x ⊛ d z) :=
  certified Table.ok15 (Debris.tested 15 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base) (tested 15 rfl rfl)
theorem move16 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 17 (view x (d y) ⊛ e z) (x ⊛ e z) :=
  certified Table.ok16 (Debris.tested 16 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base) (tested 16 rfl rfl)
theorem move17 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 6 (view x (e y) ⊛ t z) (y ⊛ t z) :=
  certified Table.ok17 (Debris.tested 17 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base) (tested 17 rfl rfl)
theorem move18 {x y z p : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) (bp : Big p) :
    Moves 8 (view x (e y) ⊛ rho p z) (y ⊛ rho p z) :=
  certified Table.ok18 (Debris.tested 18 rfl) (fill bx hy bz bp Engine.base Engine.base Engine.base Engine.base) (tested 18 rfl rfl)
theorem move19 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 15 (view x (e y) ⊛ d z) (y ⊛ d z) :=
  certified Table.ok19 (Debris.tested 19 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base) (tested 19 rfl rfl)
theorem move20 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 13 (view x (e y) ⊛ e z) (y ⊛ e z) :=
  certified Table.ok20 (Debris.tested 20 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base) (tested 20 rfl rfl)
theorem move21 {x z q : Tree} (bx : Cargo x) (bz : Cargo z) (bq : Big q) :
    Moves 12 (Y q x ⊛ d z) (x ⊛ d z) :=
  certified Table.ok21 (Debris.tested 21 rfl) (fill bx Debris.basic bz Engine.base bq Engine.base Engine.base Engine.base) (tested 21 rfl rfl)
theorem move22 {x z q : Tree} (bx : Cargo x) (bz : Cargo z) (bq : Big q) :
    Moves 11 (Y q x ⊛ e z) (x ⊛ e z) :=
  certified Table.ok22 (Debris.tested 22 rfl) (fill bx Debris.basic bz Engine.base bq Engine.base Engine.base Engine.base) (tested 22 rfl rfl)
theorem move23 {y z h : Tree} (hy : Cargo y) (bz : Cargo z) (bh : Big h) :
    Moves 12 (K h y ⊛ d z) (y ⊛ d z) :=
  certified Table.ok23 (Debris.tested 23 rfl) (fill Debris.basic hy bz Engine.base Engine.base bh Engine.base Engine.base) (tested 23 rfl rfl)
theorem move24 {y z h : Tree} (hy : Cargo y) (bz : Cargo z) (bh : Big h) :
    Moves 11 (K h y ⊛ e z) (y ⊛ e z) :=
  certified Table.ok24 (Debris.tested 24 rfl) (fill Debris.basic hy bz Engine.base Engine.base bh Engine.base Engine.base) (tested 24 rfl rfl)
theorem move25 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 9 (ret y (t x) ⊛ t z) (y ⊛ t z) :=
  certified Table.ok25 (Debris.tested 25 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base) (tested 25 rfl rfl)
theorem move26 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 8 (ret y (t x) ⊛ d z) (y ⊛ d z) :=
  certified Table.ok26 (Debris.tested 26 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base) (tested 26 rfl rfl)
theorem move27 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 7 (ret y (t x) ⊛ e z) (y ⊛ e z) :=
  certified Table.ok27 (Debris.tested 27 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base) (tested 27 rfl rfl)
theorem move28 {x y z p : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) (bp : Big p) :
    Moves 16 (ret y (rho p x) ⊛ t z) (p ⊛ t z) :=
  certified Table.ok28 (Debris.tested 28 rfl) (fill bx hy bz bp Engine.base Engine.base Engine.base Engine.base) (tested 28 rfl rfl)
theorem move29 {x y z p : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) (bp : Big p) :
    Moves 8 (ret y (rho p x) ⊛ d z) (y ⊛ d z) :=
  certified Table.ok29 (Debris.tested 29 rfl) (fill bx hy bz bp Engine.base Engine.base Engine.base Engine.base) (tested 29 rfl rfl)
theorem move30 {x y z p : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) (bp : Big p) :
    Moves 7 (ret y (rho p x) ⊛ e z) (y ⊛ e z) :=
  certified Table.ok30 (Debris.tested 30 rfl) (fill bx hy bz bp Engine.base Engine.base Engine.base Engine.base) (tested 30 rfl rfl)
theorem move31 {x q h Q : Tree} (bx : Cargo x) (bq : Big q) (bh : Big h) (bQ : Big Q) :
    Moves 10 (Compile.line Q h q ⊛ t x) (Q ⊛ K h (Y q x)) :=
  certified Table.ok31 (Debris.tested 31 rfl) (fill bx Debris.basic Debris.basic Engine.base bq bh bQ Engine.base) (tested 31 rfl rfl)
theorem move32 {x p : Tree} (bx : Cargo x) (bp : Big p) :
    Moves 14 (Orientation.bottom p ⊛ d x) (x ⊛ rho p x) :=
  certified Table.ok32 (Debris.tested 32 rfl) (fill bx Debris.basic Debris.basic bp Engine.base Engine.base Engine.base Engine.base) (tested 32 rfl rfl)
theorem move33 {y z h : Tree} (hy : Cargo y) (bz : Cargo z) (bh : Big h) :
    Moves 11 (K h y ⊛ t z) (h ⊛ ret y (t z)) :=
  certified Table.ok33 (Debris.tested 33 rfl) (fill Debris.basic hy bz Engine.base Engine.base bh Engine.base Engine.base) (tested 33 rfl rfl)
theorem move34 {y z p h : Tree} (hy : Cargo y) (bz : Cargo z) (bp : Big p) (bh : Big h) :
    Moves 13 (K h y ⊛ rho p z) (h ⊛ ret y (rho p z)) :=
  certified Table.ok34 (Debris.tested 34 rfl) (fill Debris.basic hy bz bp Engine.base bh Engine.base Engine.base) (tested 34 rfl rfl)
theorem move35 {x z q : Tree} (bx : Cargo x) (bz : Cargo z) (bq : Big q) :
    Moves 13 (Y q x ⊛ t z) (q ⊛ t (bridge x z)) :=
  certified Table.ok35 (Debris.tested 35 rfl) (fill bx Debris.basic bz Engine.base bq Engine.base Engine.base Engine.base) (tested 35 rfl rfl)
theorem move38 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 8 (bridge x z ⊛ d y) (x ⊛ d y) :=
  certified Table.ok38 (Debris.tested 38 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base) (tested 38 rfl rfl)
theorem move39 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 7 (bridge x z ⊛ e y) (x ⊛ e y) :=
  certified Table.ok39 (Debris.tested 39 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base) (tested 39 rfl rfl)
theorem move41 {x k : Tree} (bx : Cargo x) (bk : Big k) :
    Moves 1 (S ⊛ k ⊛ T ⊛ x) (k ⊛ x) :=
  certified Table.ok41 (Debris.tested 41 rfl) (fill bx Debris.basic Debris.basic Engine.base Engine.base Engine.base Engine.base bk) (tested 41 rfl rfl)
theorem move42 {x k : Tree} (bx : Cargo x) (bk : Big k) :
    Moves 2 (twice k ⊛ F ⊛ x) (k ⊛ (F ⊛ x)) :=
  certified Table.ok42 (Debris.tested 42 rfl) (fill bx Debris.basic Debris.basic Engine.base Engine.base Engine.base Engine.base bk) (tested 42 rfl rfl)
theorem move43 {x y : Tree} (bx : Cargo x) (hy : Cargo y) :
    Moves 2 (F ⊛ x ⊛ y) (x ⊛ y) :=
  certified Table.ok43 (Debris.tested 43 rfl) (fill bx hy Debris.basic Engine.base Engine.base Engine.base Engine.base Engine.base) (tested 43 rfl rfl)


#print axioms Relay.Veil.move4
#print axioms Relay.Veil.move10
#print axioms Relay.Veil.move28
#print axioms Relay.Veil.move31
#print axioms Relay.Veil.move32
#print axioms Relay.Veil.move34
end Relay.Veil
