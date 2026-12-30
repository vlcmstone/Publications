import RelayBootstrap

/- The certificate supplies only a clock. Both initial words, the S command,
   the residual word and the B forest are computed again in the proposition.
   A wrong parse or a heterogeneous B forest fails a literal tree equality. -/
namespace Relay.Boundary
open Bare Bare.Tree Input Packets
open Invoice (Instr)
open Segment (Seg Pos start expose)
open Homogeneous (Forest main cat)
open Machine (Eval)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def kids : Instr → Forest
  | .add k h => cat (kids k) (.cons (kids h) .nil)
  | _ => .nil
def beginsB : Instr → Bool
  | .right => true
  | .add k _ => beginsB k
  | _ => false
def leading : List Instr → Forest
  | [] => .nil
  | k::t => bif beginsB k then .cons (kids k) (leading t) else .nil
def guess : Option Pos → Forest
  | none => .nil
  | some z => leading z.left

theorem plain {l r tail o : List Tree} {d : Bool} (p : Forest)
    (h : Eval A ((b (main p + 1) ++ tail) ++ l) r d o) :
    Eval B ((Drain.words p ++ tail) ++ l) r d o := by
  rw [b,List.replicate_succ,List.cons_append,List.cons_append,List.append_assoc] at h
  rw [List.append_assoc]
  cases h with
  | left g => exact Drain.lift g (Drain.same p (tail++l))

def Cut (n : Nat) (f : Tree) (l w : List Tree) (d : Nat) (tail : List Tree) : Prop :=
  let u := start f l w
  let k := Segment.run n u
  let p := guess k
  (expose u,k.map expose,main p + 1) = ((f,l,w),some (B,Drain.words p ++ tail,[]),d)
def Miss (n : Nat) (f : Tree) (w : List Tree) : Prop :=
  let u := start f [] w
  (expose u,(Invoice.run n u.head [] u.right).isSome) = ((f,[],w),true)

theorem cut {n f l w d tail} (h : Cut n f l w d tail) :
    Seg f l w A (b d ++ tail) [] := by
  let u := start f l w
  let k := Segment.run n u
  let p := guess k
  have a : expose u = (f,l,w) := congrArg Prod.fst h
  have g : k.map expose = some (B,Drain.words p ++ tail,[]) := congrArg Prod.fst (congrArg Prod.snd h)
  have c : main p + 1 = d := congrArg Prod.snd (congrArg Prod.snd h)
  cases e : k with
  | none => rw [e] at g; contradiction
  | some z =>
    rw [e] at g
    have t : expose z = (B,Drain.words p ++ tail,[]) := Option.some.inj g
    have s := Segment.steps (n:=n) (x:=u) e
    rw [a,t] at s
    intro L R bit out v
    change Eval A ((b d ++ tail) ++ L) R bit out at v
    rw [← c] at v
    exact s L R (plain p v)

theorem miss {n f w} (h : Miss n f w) : ∃ r, Eval f [] w false r := by
  let u := start f [] w
  have a : expose u = (f,[],w) := congrArg Prod.fst h
  have g : (Invoice.run n u.head [] u.right).isSome = true := congrArg Prod.snd h
  cases e : Invoice.run n u.head [] u.right with
  | none => rw [e] at g; contradiction
  | some r =>
    have t : Invoice.render u.head = f := congrArg Prod.fst a
    have z : u.right.map Invoice.render = w := congrArg Prod.snd (congrArg Prod.snd a)
    have s := Invoice.sound e
    rw [t,z] at s
    exact ⟨r,s⟩

#print axioms Relay.Boundary.plain
#print axioms Relay.Boundary.cut
#print axioms Relay.Boundary.miss
end Relay.Boundary
