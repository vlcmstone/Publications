import RelayFabric

namespace Relay.Start
open Bare Bare.Tree OutputGuard Growth Contract Input Well Compile
open Blocks (Version)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def request (z : Tree) := app T z
def cursor (v : Version) (t : List Rows.Row) (z : Tree) (l : List Tree) :=
  chain (app (program v t) (request z)) l
def bank (v : Version) (r w : List Bool) :=
  BinaryShell.firstArg (controller v) (Blocks.body v (store v r) w)
def waste (p r : Tree) : List Tree :=
  let z := BinaryShell.firstArg p r
  let v := request z
  let k := app (app (U p) (request r)) v
  let u := app (app r v) k
  [app (request r) v,u,app (app z k) u,app (U z) v]

theorem wide {s : Tree} (h : third s ≠ S) : broad 2 s := by
  unfold broad
  cases e : third s with
  | S => exact (h e).elim
  | app a b => rw [leaves]; exact Nat.add_le_add (positive a) (positive b)

theorem ten (p r : Tree) :
    LargePath 2 10 (BinaryShell.core p r)
      (chain (app p (request (BinaryShell.firstArg p r))) (waste p r)) := by
  let z := BinaryShell.firstArg p r
  let v := request z
  let k := app (app (U p) (request r)) v
  let u := app (app r v) k
  let l := app (U z) v
  refine .go (y:=app (app F z) v) rfl ?_ ?_
  · apply wide; intro e; cases e
  refine .go (y:=app (app (U z) (U z)) v) rfl ?_ ?_
  · apply wide; intro e; cases e
  refine .go (y:=app (app z v) l) rfl ?_ ?_
  · apply wide; intro e; cases e
  refine .go (y:=chain S [request r,app (U p) (request r),v,l]) rfl ?_ ?_
  · apply wide; intro e; cases e
  refine .go (y:=chain S [S,r,v,k,l]) rfl ?_ ?_
  · apply wide; intro e; cases e
  refine .go (y:=chain S [v,app r v,k,l]) rfl ?_ ?_
  · apply wide; intro e; cases e
  refine .go (y:=chain S [S,z,k,u,l]) rfl ?_ ?_
  · apply wide; intro e; cases e
  refine .go (y:=chain S [k,app z k,u,l]) rfl ?_ ?_
  · apply wide; intro e; cases e
  refine .go (y:=chain S [p,request r,v,u,app (app z k) u,l]) rfl ?_ ?_
  · apply wide; intro e; cases e
  refine .go rfl ?_ (.nil _)
  apply wide
  intro e
  cases e

theorem quiet (p r : Tree) (h : OK p) (g : OK r) (n : r ≠ S) :
    Beacon.Notes (waste p r) [] := by
  have z := Well.firstArg h g n
  have v := appOK tee z (by simp [BinaryShell.firstArg])
  have t := appOK tee g n
  have k := appOK (appOK (unary h) t (by simp)) v (by simp)
  have u := appOK (appOK g v (by simp)) k (by simp)
  have d := appOK (appOK z k (by simp)) u (by simp)
  exact Beacon.Notes.admin _ (appOK t v (by simp)).1
    (.admin _ u.1 (.admin _ d.1 (.admin _ (appOK (unary z) v (by simp)).1 .nil)))

theorem beginAt (v : Version) (r w : List Bool) :
    ∃ l, Beacon.Notes l [] ∧ Beacon.Trace 10 (Blocks.core v (store v r) w)
      (cursor v Rows.rows (bank v r w) l) ∧ Clean.Good (cursor v Rows.rows (bank v r w) l) := by
  obtain ⟨g,n⟩ := Fabric.loaded v r w
  exact ⟨_, quiet _ _ (Fabric.compiled v Rows.rows) g n,
    Clean.trace (Fabric.valid v r w).2 (ten _ _)⟩

theorem active (v : Version) (t : List Rows.Row) (z : Tree) (l : List Tree) :
    3 ≤ LeftmostH.ar (cursor v t z l) := by
  rw [cursor,LeftmostH.width]
  exact Nat.le_trans (Compile.active v t _) (Nat.le_add_right _ _)
theorem silent (z : Tree) {t : Tree} (h : Free.Path (request z) t) :
    Lock.check t = none := by
  obtain ⟨a,b,rfl,e,_⟩ := Shield.pair h
  have v : a = S := by
    cases e with
    | nil => rfl
    | more s _ => exact (Lock.leaf.1 _ s).elim
  subst a
  exact Lock.skip (show Lock.plain (request b) by intro i g; cases g)
theorem finish (v : Version) (z : Tree) {l w} (h : Beacon.Notes l w) :
    Beacon.Goal (cursor v [] z l) w := by
  have k : Beacon.Notes (request z :: l) w :=
    ⟨.admin _ (fun _ g => silent z g) h.1,fun e =>
      (List.mem_cons.mp e).elim (fun p => by cases p) h.2⟩
  exact ⟨0,_,k,.nil _⟩

#print axioms Relay.Start.ten
#print axioms Relay.Start.quiet
#print axioms Relay.Start.beginAt
#print axioms Relay.Start.active
#print axioms Relay.Start.silent
#print axioms Relay.Start.finish
end Relay.Start
