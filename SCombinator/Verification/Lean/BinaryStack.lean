import BinaryPacket
import BinaryTime
namespace BinaryStack
open Head45 Head45.Term Routes60 Dir Indexed DoubleLog RestoreLog PowerWord
open BinaryPacket
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
abbrev Bits := List Bool
def top : Bits → Bool | [] => false | b::_ => b
def diff (b a : Bool) : Stride.Digit := ⟨1+b.toNat-a.toNat,by cases b <;> cases a <;> decide⟩
theorem delta (b a : Bool) : (diff b a).val + a.toNat = 1+b.toNat := by
  cases b <;> cases a <;> rfl
def digits : Bits → List Stride.Digit
 | [] => []
 | b::u => diff b (top u) :: digits u
def fold : List Stride.Digit → Nat
 | [] => 1
 | j::u => j.val + (fold u - 1)
theorem telescoping (x : Bits) : fold (digits x) = 1+(top x).toNat := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [digits,fold,ih,show 1+(top x).toNat-1=(top x).toNat by omega]
    exact delta _ _
theorem bounded (x : Bits) : 1 ≤ fold (digits x) ∧ fold (digits x) ≤ 2 := by
  rw [telescoping]; cases top x <;> decide

/-- Newest physical bit first. Interpreted logical symbols use marker then data. -/
def physical : Bits → Bits
 | [] => []
 | b::u => true::b::physical u
theorem marker (x : Bits) : top (physical x) = !x.isEmpty := by cases x <;> rfl
theorem pushMarker (x : Bits) (b : Bool) :
    digits (physical (b::x)) =
    diff true b :: diff b (!x.isEmpty) :: digits (physical x) := by
  rw [physical,digits,digits,marker]; rfl
theorem popMarker (x : Bits) (b : Bool) :
    top (physical (b::x))=true ∧ top (physical (b::x)).tail=b ∧
    (digits (physical (b::x))).drop 2=digits (physical x) ∧
    fold ((digits (physical (b::x))).drop 2) = 1+(!x.isEmpty).toNat := by
  rw [pushMarker]; exact ⟨rfl,rfl,rfl,by rw [List.drop_succ_cons,List.drop_succ_cons,
    List.drop_zero,telescoping,marker]⟩

def stack (x : Bits) := (digits x).flatMap inner
def lane (f : Bool) (x : Bits) := Indexed.os (1+f.toNat) ++ (stack x ++ [a0])
def probe := [b0,g0,b0,b0]
variable {R : Dir → Wd → Wd → Prop} (sys : Rules R)
variable {l r : Wd}
include sys
theorem deposit (j : Stride.Digit) (e : R C l (inner j ++ r)) :
    R C (payload 0 (give j.val) ++ l) r := by
  obtain ⟨z,c,f,u⟩ := BinaryPacket.select sys 0 2 (BinaryPacket.plain sys j.val)
    (giveOut sys _) (h:=2) (plainMass _) (plainA 3) e
  rw [← List.append_assoc (Indexed.os j.val),← Stride.osAdd,show j.val+(2-j.val)=2 by omega] at u
  exact sys.left (i:=C) (w:=[]) (balance sys f (plainA 2) u)

theorem restore (x : Bits) (e : R C l (stack x ++ a0::r)) :
    R A l (Indexed.os (1+(top x).toNat) ++ r) := by
  induction x generalizing l with
  | nil => exact sys.peek (i:=A) (w:=[]) e
  | cons b u ih =>
    rw [stack,digits,List.flatMap_cons,List.append_assoc] at e
    have d := ih (deposit sys (diff b (top u)) e)
    rw [Nat.add_comm 1] at d
    have h := sys.right (i:=A) (w:=[]) (sys.left (i:=B) (w:=[]) d)
    have z := (giveOut sys (diff b (top u)).val).left (l:=l)
      (r:=Indexed.os (top u).toNat ++ r) h
    rw [← List.append_assoc,← Stride.osAdd,delta] at z
    exact z

theorem active (x : Bits) (e : R A (probe++l) (lane false x ++ r)) :
    if top x then R A l r else R B l r := by
  rw [lane,List.append_assoc,List.append_assoc] at e
  have b1 := sys.right (i:=A) (w:=[]) (sys.left (i:=B) (w:=[]) e)
  have z := restore sys x (l:=b0::b0::l) (r:=r) (sys.left (i:=C) (w:=[]) b1)
  cases q : top x <;> rw [q] at z
  · exact sys.left (i:=B) (w:=[]) (sys.right (i:=A) (w:=[]) (sys.left (i:=B) (w:=[]) z))
  · exact sys.right (i:=A) (w:=[]) (sys.left (i:=B) (w:=[])
      (sys.right (i:=A) (w:=[]) (sys.left (i:=B) (w:=[]) z)))

theorem inactive (x : Bits) (e : R A (probe++l) (lane true x ++ r)) :
    ∃ w, R A l (w++r) := by
  rw [lane,List.append_assoc,List.append_assoc] at e
  have b1 := sys.right (i:=A) (w:=[]) (sys.left (i:=B) (w:=[]) e)
  have z := sys.peek (i:=A) (w:=[]) (sys.left (i:=C) (w:=[]) b1)
  have y : R B l (stack x ++ a0::r) := sys.left (i:=B) (w:=[])
    (sys.right (i:=A) (w:=[]) (sys.left (i:=B) (w:=[]) z))
  cases x with
  | nil => exact ⟨[],sys.right (i:=A) (w:=[]) y⟩
  | cons b x =>
    let j := diff b (top x)
    rw [stack,digits,List.flatMap_cons,List.append_assoc] at y
    have u := BinaryPacket.read sys 0 2 (BinaryPacket.plain sys j.val) (giveOut sys _)
      (h:=2) (plainMass _) (plainA 3) y
    refine ⟨Indexed.os j.val ++ (Indexed.os (2-j.val) ++ (stack x ++ [a0])),?_⟩
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    exact u

theorem hold (f z : Bool) (x : Bits)
    (e : R A (payload f.toNat (give (1+z.toNat)) ++ l) (lane f x ++ r)) :
    R A l (lane z x ++ r) := by
  rw [lane,List.append_assoc,payload,List.append_assoc,Nat.add_comm f.toNat] at e
  rw [lane,List.append_assoc]
  exact (giveOut sys _).left (balance sys (plainB _) (plainA _) e)
theorem push (f z b : Bool) (x : Bits)
    (e : R A (payload f.toNat (nested (1+z.toNat) (diff b (top x))) ++ l) (lane f x ++ r)) :
    R A l (lane z (b::x) ++ r) := by
  rw [lane,List.append_assoc,payload,List.append_assoc,Nat.add_comm f.toNat] at e
  have u := (nestedOut sys (1+z.toNat) (diff b (top x))).left
    (balance sys (plainB _) (plainA _) e)
  simp only [lane,stack,digits,List.flatMap_cons,List.append_assoc] at u ⊢
  exact u
theorem pop (f z b : Bool) (x : Bits)
    (e : R A (payload (f.toNat+3) (give (1+z.toNat)) ++ l) (lane f (b::x) ++ r)) :
    R A l (lane z x ++ r) := by
  rw [lane,stack,digits,List.flatMap_cons,List.append_assoc,List.append_assoc,
    List.append_assoc,payload,List.append_assoc,show f.toNat+3+1=1+f.toNat+3 by omega,
    Stride.lsAdd,List.append_assoc] at e
  have a := balance sys (plainB (1+f.toNat)) (plainA _) e
  have d := Packet.done (innerCost sys (diff b (top x))) (plainB 3) a
  rw [lane,List.append_assoc,List.append_assoc]
  exact (giveOut sys _).left d

omit sys in
theorem timedRead (x : Bits) :
    ∃ k c, BinaryRoute.Segment C [] (stack x ++ [a0]) A [] (Indexed.os (1+(top x).toNat)) k c := by
  let R := BinaryRoute.Reach C [] (stack x ++ [a0])
  have e : R C [] (stack x ++ a0::[]) := ⟨0,0,.nil⟩
  have g := restore (BinaryRoute.reachRules _ _ _) x e
  rw [List.append_nil] at g
  exact g
#print axioms telescoping
#print axioms popMarker
#print axioms push
#print axioms pop
#print axioms hold
#print axioms active
#print axioms inactive
#print axioms timedRead
end BinaryStack
