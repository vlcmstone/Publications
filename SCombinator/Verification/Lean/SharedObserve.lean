import SharedDAG
namespace SharedDAG
open Bare Bare.Tree
set_option maxHeartbeats 2400000
variable {h : Heap} {s : Stack} {w : List Tree} {i n : Nat} {t : Tree}

/-- Inspect only the first d levels. Missing edges are unreachable for Ref. -/
def view (h : Heap) : Nat → Nat → Tree
 | 0,_ => S
 | d+1,i => match h[i]? with
   | some (.pair j k) => app (view h d j) (view h d k)
   | _ => S
def clip : Nat → Tree → Tree
 | 0,_ => S
 | _+1,S => S
 | d+1,app a b => app (clip d a) (clip d b)
theorem projection (p : Ref h i t) (n : Nat) : view h n i = clip n t := by
  induction p generalizing n with
  | leaf e => cases n <;> simp [view,clip,e]
  | pair e _ _ _ _ l r => cases n <;> simp [view,clip,e,l,r]

def enough : Nat → Tree → Bool
 | 0,_ => false
 | _+1,S => true
 | d+1,app a b => enough d a && enough d b
theorem test {v : Tree} (p : enough n t = true) : clip n v = t ↔ v = t := by
  induction t generalizing n v with
  | S => cases n <;> cases v <;> simp_all [enough,clip]
  | app a b l r =>
    cases n with
    | zero => contradiction
    | succ n =>
      simp only [enough,Bool.and_eq_true] at p
      cases v <;> simp [clip,l p.1,r p.2]

theorem localRead (t : Tree) : Lock.check (clip 12 t) = Lock.check t := by
  have key (b : Bool) (x : Tree) : clip 11 x = Lock.tag b ↔ x=Lock.tag b :=
    test (by cases b <;> decide)
  cases t with
  | S => rfl
  | app a b =>
    cases b with
    | S => rfl
    | app c d =>
      cases d with
      | S => rfl
      | app e f =>
        cases e with
        | S => rfl
        | app l r =>
          cases l with
          | app => rfl
          | S => cases r <;> simp only [clip,Lock.check,key]
def output (v : State) :=
  (v.2.flatMap (fun i => (Lock.check (view v.1 12 i)).toList)).reverse
def accept (v : State) :=
  (v.2.drop 2).any fun i => decide (view v.1 12 i = Beacon.flag)
def flat (v : State) :=
  match v.2 with
  | _::_::i::_ => decide (view v.1 1 i = S)
  | _ => false
theorem notes (g : Refs h s w) :
    s.flatMap (fun i => (Lock.check (view h 12 i)).toList) =
      w.flatMap (fun t => (Lock.check t).toList) := by
  induction g with
  | nil => rfl
  | cons u _ ih => rw [List.flatMap_cons,List.flatMap_cons,projection u,localRead,ih]
theorem member (g : Refs h s w) (n : Nat) :
    ((s.drop n).any fun i => decide (view h 12 i = Beacon.flag)) = true ↔
      Beacon.flag ∈ w.drop n := by
  induction g generalizing n with
  | nil => simp
  | @cons i t s w p _ ih =>
    cases n with
    | zero =>
      have f : view h 12 i = Beacon.flag ↔ Beacon.flag=t := by
        rw [projection p,test (by decide : enough 12 Beacon.flag = true),eq_comm]
      have a := ih 0
      simp only [List.drop_zero] at a ⊢
      rw [List.any_cons,Bool.or_eq_true,decide_eq_true_eq,f,a,List.mem_cons]
    | succ n => exact ih n

theorem decoded {v : State} (g : Represents v t) : output v = Interfaces.stream t := by
  rw [← Interfaces.exactRead]
  exact congrArg List.reverse (notes g)
theorem observed {v : State} (g : Represents v t) : accept v = true ↔ Beacon.On t :=
  member g 2
theorem event {v : State} (g : Represents v t) : flat v = true ↔ BareEvent.flat t := by
  rw [BareEvent.sizeSignal,LogProof.Dup]
  rcases v with ⟨h,s⟩
  change Refs h s (args t []) at g
  generalize args t [] = w at g ⊢
  cases g with
  | nil => simp [flat]
  | cons _ a =>
    cases a with
    | nil => simp [flat]
    | cons _ b =>
      cases b with
      | nil => simp [flat]
      | cons q _ =>
        simp only [flat,decide_eq_true_eq,projection q,test (by decide : enough 1 S = true)]
        simp
#print axioms decoded
#print axioms observed
#print axioms event
end SharedDAG
