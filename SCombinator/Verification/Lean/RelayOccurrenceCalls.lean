import RelayOccurrenceMoves

/- Specialize the projection proof at each call site used by the
   physical evaluator. The three exceptional stamps are handled separately. -/
/- Specialization of RelayRadiusCalls to Tagged.Window.
   The restart now requires the actual old anchor of the marked orbit. -/
namespace Relay.Occurrence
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
  certified Table.ok1 rfl rfl (Debris.tested 1 rfl) (fill bx Debris.basic Debris.basic Engine.base Engine.base bh Engine.base bk) (Veil.tested 1 rfl rfl) (Intact.small (by decide))
theorem move2 {x : Tree} (bx : Cargo x) :
    Moves 3 (A ⊛ x) (x ⊛ t x) :=
  certified Table.ok2 rfl rfl (Debris.tested 2 rfl) (fill bx Debris.basic Debris.basic Engine.base Engine.base Engine.base Engine.base Engine.base) (Veil.tested 2 rfl rfl) (Intact.small (by decide))
theorem move3 {x : Tree} (bx : Cargo x) :
    Moves 25 (B ⊛ x) (x ⊛ d x) :=
  certified Table.ok3 rfl rfl (Debris.tested 3 rfl) (fill bx Debris.basic Debris.basic Engine.base Engine.base Engine.base Engine.base Engine.base) (Veil.tested 3 rfl rfl) (fun _ _ e => Intact.bop e)
theorem move4 {x : Tree} (bx : Cargo x) :
    Moves 22 (G ⊛ x) (x ⊛ e x) :=
  certified Table.ok4 rfl rfl (Debris.tested 4 rfl) (fill bx Debris.basic Debris.basic Engine.base Engine.base Engine.base Engine.base Engine.base) (Veil.tested 4 rfl rfl) (fun _ _ e => Intact.cLong e)
theorem move5 {x y h : Tree} (bx : Cargo x) (hy : Cargo y) (bh : Big h) :
    Moves 3 (cell h x ⊛ y) (h ⊛ view x y) :=
  certified Table.ok5 rfl rfl (Debris.tested 5 rfl) (fill bx hy Debris.basic Engine.base Engine.base bh Engine.base Engine.base) (Veil.tested 5 rfl rfl) (Intact.small (by decide))
theorem move7 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 9 (Engine.plain x y ⊛ d z) (y ⊛ d z) :=
  certified Table.ok7 rfl rfl (Debris.tested 7 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base) (Veil.tested 7 rfl rfl) (Intact.small (by decide))
theorem move8 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 8 (Engine.plain x y ⊛ e z) (y ⊛ e z) :=
  certified Table.ok8 rfl rfl (Debris.tested 8 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base) (Veil.tested 8 rfl rfl) (Intact.small (by decide))
theorem move9 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 9 (view x (t y) ⊛ t z) (x ⊛ t z) :=
  certified Table.ok9 rfl rfl (Debris.tested 9 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base) (Veil.tested 9 rfl rfl) (Intact.small (by decide))
theorem move10 {x y z p : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) (bp : Big p) :
    Moves 11 (view x (t y) ⊛ rho p z) (x ⊛ rho p z) :=
  certified Table.ok10 rfl rfl (Debris.tested 10 rfl) (fill bx hy bz bp Engine.base Engine.base Engine.base Engine.base) (Veil.tested 10 rfl rfl) (Intact.small (by decide))
theorem move11 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 11 (view x (t y) ⊛ d z) (y ⊛ d z) :=
  certified Table.ok11 rfl rfl (Debris.tested 11 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base) (Veil.tested 11 rfl rfl) (Intact.small (by decide))
theorem move12 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 10 (view x (t y) ⊛ e z) (y ⊛ e z) :=
  certified Table.ok12 rfl rfl (Debris.tested 12 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base) (Veil.tested 12 rfl rfl) (Intact.small (by decide))
theorem move13 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 7 (view x (d y) ⊛ t z) (y ⊛ t z) :=
  certified Table.ok13 rfl rfl (Debris.tested 13 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base) (Veil.tested 13 rfl rfl) (Intact.small (by decide))
theorem move14 {x y z p : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) (bp : Big p) :
    Moves 9 (view x (d y) ⊛ rho p z) (y ⊛ rho p z) :=
  certified Table.ok14 rfl rfl (Debris.tested 14 rfl) (fill bx hy bz bp Engine.base Engine.base Engine.base Engine.base) (Veil.tested 14 rfl rfl) (Intact.small (by decide))
theorem move15 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 18 (view x (d y) ⊛ d z) (x ⊛ d z) :=
  certified Table.ok15 rfl rfl (Debris.tested 15 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base) (Veil.tested 15 rfl rfl) (Intact.small (by decide))
theorem move16 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 17 (view x (d y) ⊛ e z) (x ⊛ e z) :=
  certified Table.ok16 rfl rfl (Debris.tested 16 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base) (Veil.tested 16 rfl rfl) (Intact.small (by decide))
theorem move17 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 6 (view x (e y) ⊛ t z) (y ⊛ t z) :=
  certified Table.ok17 rfl rfl (Debris.tested 17 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base) (Veil.tested 17 rfl rfl) (Intact.small (by decide))
theorem move18 {x y z p : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) (bp : Big p) :
    Moves 8 (view x (e y) ⊛ rho p z) (y ⊛ rho p z) :=
  certified Table.ok18 rfl rfl (Debris.tested 18 rfl) (fill bx hy bz bp Engine.base Engine.base Engine.base Engine.base) (Veil.tested 18 rfl rfl) (Intact.small (by decide))
theorem move19 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 15 (view x (e y) ⊛ d z) (y ⊛ d z) :=
  certified Table.ok19 rfl rfl (Debris.tested 19 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base) (Veil.tested 19 rfl rfl) (Intact.small (by decide))
theorem move20 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 13 (view x (e y) ⊛ e z) (y ⊛ e z) :=
  certified Table.ok20 rfl rfl (Debris.tested 20 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base) (Veil.tested 20 rfl rfl) (Intact.small (by decide))
theorem move21 {x z q : Tree} (bx : Cargo x) (bz : Cargo z) (bq : Big q) :
    Moves 12 (Y q x ⊛ d z) (x ⊛ d z) :=
  certified Table.ok21 rfl rfl (Debris.tested 21 rfl) (fill bx Debris.basic bz Engine.base bq Engine.base Engine.base Engine.base) (Veil.tested 21 rfl rfl) (Intact.small (by decide))
theorem move22 {x z q : Tree} (bx : Cargo x) (bz : Cargo z) (bq : Big q) :
    Moves 11 (Y q x ⊛ e z) (x ⊛ e z) :=
  certified Table.ok22 rfl rfl (Debris.tested 22 rfl) (fill bx Debris.basic bz Engine.base bq Engine.base Engine.base Engine.base) (Veil.tested 22 rfl rfl) (Intact.small (by decide))
theorem move23 {y z h : Tree} (hy : Cargo y) (bz : Cargo z) (bh : Big h) :
    Moves 12 (K h y ⊛ d z) (y ⊛ d z) :=
  certified Table.ok23 rfl rfl (Debris.tested 23 rfl) (fill Debris.basic hy bz Engine.base Engine.base bh Engine.base Engine.base) (Veil.tested 23 rfl rfl) (Intact.small (by decide))
theorem move24 {y z h : Tree} (hy : Cargo y) (bz : Cargo z) (bh : Big h) :
    Moves 11 (K h y ⊛ e z) (y ⊛ e z) :=
  certified Table.ok24 rfl rfl (Debris.tested 24 rfl) (fill Debris.basic hy bz Engine.base Engine.base bh Engine.base Engine.base) (Veil.tested 24 rfl rfl) (Intact.small (by decide))
theorem move25 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 9 (ret y (t x) ⊛ t z) (y ⊛ t z) :=
  certified Table.ok25 rfl rfl (Debris.tested 25 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base) (Veil.tested 25 rfl rfl) (Intact.small (by decide))
theorem move26 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 8 (ret y (t x) ⊛ d z) (y ⊛ d z) :=
  certified Table.ok26 rfl rfl (Debris.tested 26 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base) (Veil.tested 26 rfl rfl) (Intact.small (by decide))
theorem move27 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 7 (ret y (t x) ⊛ e z) (y ⊛ e z) :=
  certified Table.ok27 rfl rfl (Debris.tested 27 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base) (Veil.tested 27 rfl rfl) (Intact.small (by decide))
theorem move28 {x y z p : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) (bp : Big p) :
    Moves 16 (ret y (rho p x) ⊛ t z) (p ⊛ t z) :=
  certified Table.ok28 rfl rfl (Debris.tested 28 rfl) (fill bx hy bz bp Engine.base Engine.base Engine.base Engine.base) (Veil.tested 28 rfl rfl) (Intact.small (by decide))
theorem move29 {x y z p : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) (bp : Big p) :
    Moves 8 (ret y (rho p x) ⊛ d z) (y ⊛ d z) :=
  certified Table.ok29 rfl rfl (Debris.tested 29 rfl) (fill bx hy bz bp Engine.base Engine.base Engine.base Engine.base) (Veil.tested 29 rfl rfl) (Intact.small (by decide))
theorem move30 {x y z p : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) (bp : Big p) :
    Moves 7 (ret y (rho p x) ⊛ e z) (y ⊛ e z) :=
  certified Table.ok30 rfl rfl (Debris.tested 30 rfl) (fill bx hy bz bp Engine.base Engine.base Engine.base Engine.base) (Veil.tested 30 rfl rfl) (Intact.small (by decide))
theorem move31 {x q h Q : Tree} (bx : Cargo x) (bq : Big q) (bh : Big h) (bQ : Big Q) :
    Moves 10 (Compile.line Q h q ⊛ t x) (Q ⊛ K h (Y q x)) :=
  certified Table.ok31 rfl rfl (Debris.tested 31 rfl) (fill bx Debris.basic Debris.basic Engine.base bq bh bQ Engine.base) (Veil.tested 31 rfl rfl) (Intact.small (by decide))
theorem move32 {x p : Tree} (bx : Cargo x) (bp : Big p) :
    Moves 14 (Orientation.bottom p ⊛ d x) (x ⊛ rho p x) :=
  certified Table.ok32 rfl rfl (Debris.tested 32 rfl) (fill bx Debris.basic Debris.basic bp Engine.base Engine.base Engine.base Engine.base) (Veil.tested 32 rfl rfl) (Intact.small (by decide))
theorem move33 {y z h : Tree} (hy : Cargo y) (bz : Cargo z) (bh : Big h) :
    Moves 11 (K h y ⊛ t z) (h ⊛ ret y (t z)) :=
  certified Table.ok33 rfl rfl (Debris.tested 33 rfl) (fill Debris.basic hy bz Engine.base Engine.base bh Engine.base Engine.base) (Veil.tested 33 rfl rfl) (Intact.small (by decide))
theorem move34 {y z p h : Tree} (hy : Cargo y) (bz : Cargo z) (bp : Big p) (bh : Big h) :
    Moves 13 (K h y ⊛ rho p z) (h ⊛ ret y (rho p z)) :=
  certified Table.ok34 rfl rfl (Debris.tested 34 rfl) (fill Debris.basic hy bz bp Engine.base bh Engine.base Engine.base) (Veil.tested 34 rfl rfl) (Intact.small (by decide))
theorem move35 {x z q : Tree} (bx : Cargo x) (bz : Cargo z) (bq : Big q) :
    Moves 13 (Y q x ⊛ t z) (q ⊛ t (bridge x z)) :=
  certified Table.ok35 rfl rfl (Debris.tested 35 rfl) (fill bx Debris.basic bz Engine.base bq Engine.base Engine.base Engine.base) (Veil.tested 35 rfl rfl) (Intact.small (by decide))
theorem move38 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 8 (bridge x z ⊛ d y) (x ⊛ d y) :=
  certified Table.ok38 rfl rfl (Debris.tested 38 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base) (Veil.tested 38 rfl rfl) (Intact.small (by decide))
theorem move39 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 7 (bridge x z ⊛ e y) (x ⊛ e y) :=
  certified Table.ok39 rfl rfl (Debris.tested 39 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base) (Veil.tested 39 rfl rfl) (Intact.small (by decide))
theorem move41 {x k : Tree} (bx : Cargo x) (bk : Big k) :
    Moves 1 (S ⊛ k ⊛ T ⊛ x) (k ⊛ x) :=
  certified Table.ok41 rfl rfl (Debris.tested 41 rfl) (fill bx Debris.basic Debris.basic Engine.base Engine.base Engine.base Engine.base bk) (Veil.tested 41 rfl rfl) (Intact.small (by decide))
theorem move42 {x k : Tree} (bx : Cargo x) (bk : Big k) :
    Moves 2 (twice k ⊛ F ⊛ x) (k ⊛ (F ⊛ x)) :=
  certified Table.ok42 rfl rfl (Debris.tested 42 rfl) (fill bx Debris.basic Debris.basic Engine.base Engine.base Engine.base Engine.base bk) (Veil.tested 42 rfl rfl) (Intact.small (by decide))
theorem move43 {x y : Tree} (bx : Cargo x) (hy : Cargo y) :
    Moves 2 (F ⊛ x ⊛ y) (x ⊛ y) :=
  certified Table.ok43 rfl rfl (Debris.tested 43 rfl) (fill bx hy Debris.basic Engine.base Engine.base Engine.base Engine.base Engine.base) (Veil.tested 43 rfl rfl) (Intact.small (by decide))


#print axioms Relay.Occurrence.move4
#print axioms Relay.Occurrence.move10
#print axioms Relay.Occurrence.move28
#print axioms Relay.Occurrence.move31
#print axioms Relay.Occurrence.move32
#print axioms Relay.Occurrence.move34
end Relay.Occurrence
