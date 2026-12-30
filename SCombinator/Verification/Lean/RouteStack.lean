import RouteCount
namespace RouteStack
open Routes60 Dir Indexed DoubleLog RestoreLog PowerWord
open BinaryPacket BinaryStack RouteParts
open BinaryStack (lane stack top digits diff)
set_option maxHeartbeats 3200000
set_option maxRecDepth 11000
def physical : List Bool → List Bool
 | [] => [false,false]
 | b::u => false::b::true::physical u

theorem floor (x : List Bool) : top (physical x) = false := by cases x <;> rfl
theorem value (x : List Bool) : top ((physical x).drop 1) = top x := by cases x <;> rfl
theorem occupied (x : List Bool) : top ((physical x).drop 2) = !x.isEmpty := by cases x <;> rfl
theorem triple (b : Bool) (x : List Bool) :
    digits (physical (b::x)) = RouteCount.bit b ++ digits (physical x) := by
  rw [physical,digits,digits,digits,floor]
  cases b <;> rfl

variable {R : Dir → Wd → Wd → Prop} (sys : Rules R)
variable {l r : Wd}
include sys
theorem push (b : Bool) (x : List Bool)
    (e : R A (payload 0 (op A (emission (RouteCount.bit b))) ++ l) (lane false (physical x) ++ r)) :
    R A l (lane false (physical (b::x)) ++ r) := by
  rw [lane,List.append_assoc,List.append_assoc] at e
  have t := (packet sys (RouteCount.bit b)).2.1 (l:=l)
    (r:=stack (physical x) ++ ([a0]++r))
    (sys.right (i:=A) (w:=[]) (sys.left (i:=B) (w:=[]) e))
  simp only [lane,stack,triple,List.flatMap_append,List.append_assoc]
  simp only [RouteParts.output,layer,List.cons_append,stack] at t
  exact t

theorem discard (b : Bool) (x : List Bool) (k : Nat)
    (e : R A (ls (3+k) ++ l) (stack (b::x) ++ r)) :
    R A (ls k ++ l) (stack x ++ r) := by
  rw [stack,digits,List.flatMap_cons,List.append_assoc,Stride.lsAdd,List.append_assoc] at e
  exact Packet.done (innerCost sys (diff b (top x))) (plainB 3) e

theorem edit (xs ys : List Bool) (k : Nat)
    (consume : ∀ {l r}, R A (ls k ++ l) (stack xs ++ r) → R A l (stack ys ++ r))
    (e : R A (payload k (give 1) ++ l) (lane false xs ++ r)) :
    R A l (lane false ys ++ r) := by
  rw [lane,List.append_assoc,List.append_assoc,payload,List.append_assoc,
      Nat.add_comm k 1,Stride.lsAdd,List.append_assoc] at e
  have t := consume (sys.right (i:=A) (w:=[]) (sys.left (i:=B) (w:=[]) e))
  rw [lane,List.append_assoc,List.append_assoc]
  exact (giveOut sys 1).left t

theorem pop (b : Bool) (x : List Bool)
    (e : R A (payload 9 (give 1) ++ l) (lane false (physical (b::x)) ++ r)) :
    R A l (lane false (physical x) ++ r) := by
  exact edit sys _ _ 9 (fun z => discard sys _ _ 0 (discard sys _ _ 3 (discard sys _ _ 6 z))) e

theorem guard (x : List Bool) (e : R A (payload 3 (give 1) ++ (BinaryStack.probe++l)) (lane false (physical x) ++ r)) :
    if top x then R A l r else R B l r := by
  have q : R A (BinaryStack.probe++l) (lane false ((physical x).drop 1) ++ r) := by
    cases x <;> exact edit sys _ _ 3 (fun z => discard sys _ _ 0 z) e
  have t := active sys _ q
  rwa [value] at t

theorem empty (x : List Bool) (e : R A (payload 6 (give 1) ++ (BinaryStack.probe++l)) (lane false (physical x) ++ r)) :
    if !x.isEmpty then R A l r else R B l r := by
  have q : R A (BinaryStack.probe++l) (lane false ((physical x).drop 2) ++ r) := by
    cases x <;> exact edit sys _ _ 6 (fun z => discard sys _ _ 0 (discard sys _ _ 3 z)) e
  have t := active sys _ q
  rwa [occupied] at t
#print axioms triple
#print axioms push
#print axioms pop
#print axioms guard
#print axioms empty
end RouteStack
