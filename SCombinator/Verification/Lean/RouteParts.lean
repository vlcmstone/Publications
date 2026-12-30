import BinaryStack
namespace RouteParts
open Routes60 Dir Indexed DoubleLog RestoreLog PowerWord BinaryPacket
set_option maxHeartbeats 2600000
set_option maxRecDepth 11000
variable {R : Dir → Wd → Wd → Prop} (sys : Rules R)
variable {v w l r : Wd} {a b h k n : Nat}
include sys
/-- Compressed peeking is safe only when the subsequent stock suffices. -/
theorem retain (f : Hom A w a b) (p : n < a) (e : R C l (w++r)) :
    ∃ z c d, Hom A z c d ∧ n < c ∧ R A l (z++r) := by
  cases f with
  | nil => omega
  | @push u t a b c d f g =>
    have y := sys.peek (i:=A) (w:=u) e
    obtain ⟨z,k,h,w⟩ := drainA sys f y
    refine ⟨_,_,_,h.join (f.join (Hom.push f g)),by omega,?_⟩
    rw [List.append_assoc,List.append_assoc]; exact w

theorem take (f : Hom A w a b) (p : n < a) (e : R A (b0::l) (w++r)) :
    ∃ z c d, Hom A z c d ∧ n ≤ c ∧ R A l (z++r) := by
  cases a with
  | zero => omega
  | succ a =>
    obtain ⟨z,d,q,h⟩ := spendA sys f (sys.left (i:=B) (w:=[]) e)
    exact ⟨z,a,d,q,by omega,h⟩

theorem two (f : Hom A w a b) (p : 2 ≤ a) (e : R A (b0::b0::l) (w++r)) :
    ∃ z, R A l (z++r) := by
  obtain ⟨_,_,_,h,m,x⟩ := take sys f (n:=1) (by omega) e
  obtain ⟨_,_,_,_,_,y⟩ := take sys h (n:=0) (by omega) x
  exact ⟨_,y⟩
theorem inactive (f : Hom A w a b) (p : 3 ≤ a) (stack : Bool)
    (e : R C ((if stack then BinaryStack.probe else [b0,b0]) ++ l) (w++r)) :
    ∃ z, R A l (z++r) := by
  obtain ⟨z,c,d,h,m,x⟩ := retain sys f (n:=2) (by omega) e
  cases stack
  · exact two sys h (by omega) x
  · obtain ⟨_,_,_,q,g,t⟩ := take sys h (n:=2) m x
    obtain ⟨_,_,_,u,j,v⟩ := retain sys q (n:=1) (by omega) (sys.left (i:=C) (w:=[]) t)
    exact two sys u (by omega) v

def layer (ds : List Stride.Digit) := ds.flatMap inner
theorem skipLayers (ds : List Stride.Digit) : Packet R (layer ds) (3*ds.length) := by
  induction ds with
  | nil => exact fun g e => cutB sys (n:=0) g e
  | cons j ds ih =>
    rw [layer,List.flatMap_cons,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact Packet.seq (innerCost sys j) ih
theorem layers (ds : List Stride.Digit)
    (e : R A (layer ds ++ l) (Indexed.os (4*ds.length) ++ r)) :
    R A l r := by
  induction ds with
  | nil => exact e
  | cons j ds ih =>
    rw [layer,List.flatMap_cons,List.append_assoc,List.length_cons,Nat.mul_succ,
        Nat.add_comm (4*ds.length),Stride.osAdd 4,
        show Indexed.os 4 = Indexed.os 3 ++ Indexed.os 1 by rfl,List.append_assoc,List.append_assoc] at e
    obtain ⟨_,_,q,y⟩ := BinaryPacket.write sys 0 2 (BinaryPacket.plain sys j.val)
      (giveOut sys _) (h:=2) (plainMass _) (plainA 3) (plainA 3) e
    rw [q.zero] at y
    exact ih y

def emission (ds : List Stride.Digit) := Indexed.os (1+4*ds.length) ++ layer ds
def output (ds : List Stride.Digit) := a0 :: layer ds
theorem emitting (ds : List Stride.Digit)
    (e : R A (emission ds ++ l) (emission ds ++ r)) : R A l (output ds ++ r) := by
  rw [emission,List.append_assoc,List.append_assoc] at e
  have t := stripA sys (1+4*ds.length) e
  rw [Nat.add_comm 1,Stride.osAdd,List.append_assoc] at t
  exact layers sys ds t
theorem packet (ds : List Stride.Digit) :
    Packet R (output ds) (1+3*ds.length) ∧ Emits R (op A (emission ds)) (output ds) := by
  exact ⟨Packet.seq (BinaryPacket.plain sys 1) (skipLayers sys ds),
    fun e => emitting sys ds (sys.left (i:=A) (w:=emission ds) e),
    fun e => emitting sys ds (sys.right (i:=A) (w:=emission ds) e)⟩

def tail (h e : Nat) := [op A (mass A e)] ++ Indexed.os (h-e)
omit sys in
theorem echo (p : k ≤ h) : Hom A (tail h k) (h+1) k := by
  have t := (rightUnit (numeric A k)).join (plainA (h-k))
  rw [show k+1+(h-k)=h+1 by omega] at t
  exact t

theorem cost11 (ds : List Stride.Digit) (p : ds.length ≤ 3) (d : Nat) (e : k ≤ h) :
    Packet R (BinaryPacket.tile (mass B (h+(1+3*ds.length)+1)) (tail h k) d
        (1+3*ds.length) 10 (op A (emission ds))) 11 :=
  BinaryPacket.skip sys d (by omega : 1+3*ds.length ≤ 10)
    (packet sys ds).1 (packet sys ds).2 (numeric _ _) (echo e)
#print axioms inactive
#print axioms packet
#print axioms cost11
end RouteParts
