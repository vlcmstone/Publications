import RelayVeilArm
import RelayRegion

/- Startup has a single opening at index 0. Its pad is ignored
   even when developed. The other twelve steps are closed. -/
namespace Relay.SignalPath
open Bare Bare.Tree Contract OutputGuard Input
open Start (request waste)
open Blocks (Version)
open Placement (Initial)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem automatic {x y : Tree} (e : H x=some y)
    (k : (args x [])[0]?=some S ∨ ∀ j, (args x [])[1]?≠some (Boot.marker j)) :
    Veil.Closed x y := by
  have t : chain S (args x [])=x := Contract.build x []
  unfold H at e
  generalize args x []=w at e k t
  match w with
  | [] | [_] | [_,_] => contradiction
  | f::g::x::r =>
    change some (chain (app (app f x) (app g x)) r) = some y at e
    rw [← t,← Option.some.inj e]
    apply Veil.Closed.extra (x:=app (app (app S f) g) x) _ r
    exact .fire _ _ _ (k.imp Option.some.inj (fun h j e => h j (congrArg some e)))

theorem ten (p r : Tree) :
    Veil.Steps 10 (BinaryShell.core p r)
      (chain (app p (request (BinaryShell.firstArg p r))) (waste p r)) := by
  let z := BinaryShell.firstArg p r
  let v := request z
  let k := app (app (U p) (request r)) v
  let u := app (app r v) k
  let l := app (U z) v
  refine .go (y:=app (app F z) v) rfl ?_ ?_ ?_
  · apply Start.wide; intro e; cases e
  · apply automatic rfl; right;intro i e;cases e
  refine .go (y:=app (app (U z) (U z)) v) rfl ?_ ?_ ?_
  · apply Start.wide; intro e; cases e
  · apply automatic rfl; left;rfl
  refine .go (y:=app (app z v) l) rfl ?_ ?_ ?_
  · apply Start.wide; intro e; cases e
  · apply automatic rfl;right;intro i e
    have a : BinaryShell.firstArg p r = Boot.key i := (app.inj (Option.some.inj e)).2
    have b : BinaryShell.data r ≠ S := by intro h; cases h
    exact b (app.inj a).2
  refine .go (y:=chain S [request r,app (U p) (request r),v,l]) rfl ?_ ?_ ?_
  · apply Start.wide; intro e; cases e
  · apply automatic rfl; left;rfl
  refine .go (y:=chain S [S,r,v,k,l]) rfl ?_ ?_ ?_
  · apply Start.wide; intro e; cases e
  · apply automatic rfl; right;intro i e;cases e
  refine .go (y:=chain S [v,app r v,k,l]) rfl ?_ ?_ ?_
  · apply Start.wide; intro e; cases e
  · apply automatic rfl; left;rfl
  refine .go (y:=chain S [S,z,k,u,l]) rfl ?_ ?_ ?_
  · apply Start.wide; intro e; cases e
  · apply automatic rfl;right;intro i e
    have a : request z = Boot.key i := (app.inj (Option.some.inj e)).2
    have b : BinaryShell.firstArg p r ≠ S := by intro h; cases h
    exact b (app.inj a).2
  refine .go (y:=chain S [k,app z k,u,l]) rfl ?_ ?_ ?_
  · apply Start.wide; intro e; cases e
  · apply automatic rfl; left;rfl
  refine .go (y:=chain S [p,request r,v,u,app (app z k) u,l]) rfl ?_ ?_ ?_
  · apply Start.wide; intro e; cases e
  · apply automatic rfl;right;intro i e
    have a : BinaryShell.firstArg p r = S := (app.inj (Option.some.inj e)).1
    cases a
  refine .go rfl ?_ ?_ (.nil _)
  · apply Start.wide; intro e; cases e
  · apply automatic rfl; right;intro i e;cases e


theorem warm (p r : Tree) :
    Veil.Steps 2 (BinaryShell.seed p r)
      (app (BinaryShell.core p r) (BinaryShell.residue p r)) := by
  refine .go (y:=BinaryShell.mid p r) rfl ?_ ?_ ?_
  · apply Start.wide;intro e;cases e
  · apply automatic rfl;right;intro i e;cases e
  refine .go rfl ?_ ?_ (.nil _)
  · apply Start.wide;intro e;cases e
  · apply automatic rfl;right;intro i e;cases e

#print axioms Relay.SignalPath.automatic
#print axioms Relay.SignalPath.ten
#print axioms Relay.SignalPath.warm
end Relay.SignalPath
