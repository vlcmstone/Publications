import RelayKernel
import RelayBoot
import RelayDelta

/- The physical wrapper, including the actual first S step.
   Neither the program nor the data are inspected. -/
namespace Relay.Opening
open Bare Bare.Tree OutputGuard Growth Contract LeftmostH
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def dups (p r : Tree) : List Tree :=
  let z := BinaryShell.firstArg p r
  let v := app T z
  let k := app (app (app S p) (app T r)) v
  let u := app (app r v) k
  [app T r,app T r,z,z,z,v,app T r,v,v,k,k,u,v]

def finish (p r : Tree) : Tree :=
  let z := BinaryShell.firstArg p r
  let v := app T z
  let k := app (app (app S p) (app T r)) v
  let u := app (app r v) k
  chain (app p v) [app (app T r) v,u,app (app z k) u,app (app S z) v,
    BinaryShell.residue p r,Boot.pad r]

theorem trace (p r : Tree) : Trace (Boot.seed p r) (dups p r) (finish p r) := by
  unfold dups
  refine .next rfl rfl ?_
  refine .next rfl rfl ?_
  refine .next rfl rfl ?_
  refine .next rfl rfl ?_
  refine .next rfl rfl ?_
  refine .next rfl rfl ?_
  refine .next rfl rfl ?_
  refine .next rfl rfl ?_
  refine .next rfl rfl ?_
  refine .next rfl rfl ?_
  refine .next rfl rfl ?_
  refine .next rfl rfl ?_
  refine .next rfl rfl ?_
  exact .nil _

def pattern (a b : Nat) : List Nat :=
  let z := (1+a+b)%2
  [b,b,z,z,z,z,b,z,z,0,0,(1+a)%2,z]
theorem letters (p r : Tree) :
    (dups p r).map (fun t => leaves t % 2) = pattern (leaves p%2) (leaves r%2) := by
  simp only [dups,BinaryShell.firstArg,BinaryShell.top,BinaryShell.data,T,leaves,
    List.map_cons,List.map_nil,pattern,List.cons.injEq]
  repeat' apply And.intro
  all_goals first | trivial | omega

theorem complement {t u : Tree} (h : H t = some u) :
    Delta.inc t u = (!Delta.odd (third t)) := by
  unfold Delta.inc Delta.odd Delta.bit
  rw [Delta.head h]
  have g := Growth.positive (third t)
  by_cases e : leaves (third t) % 2 = 1
  · have j : (leaves (third t) - 1) % 2 ≠ 1 := by omega
    simp [e,j]
  · have j : (leaves (third t) - 1) % 2 = 1 := by omega
    simp [e,j]

#print axioms Relay.Opening.trace
#print axioms Relay.Opening.letters
#print axioms Relay.Opening.complement
end Relay.Opening
