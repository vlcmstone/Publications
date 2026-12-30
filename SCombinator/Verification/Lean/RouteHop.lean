import RouteWriter
namespace RouteHop
open Routes60 Dir Indexed DoubleLog RestoreLog PowerWord
open BinaryPacket RouteParts RouteWriter
set_option maxHeartbeats 2600000
set_option maxRecDepth 11000
def size (t : Part) := 1+3*t.ds.length
def ok (t : Part) := size t ≤ t.k
def pay (t : Part) := payload t.delay (op A (emission t.ds))
def post (t : Part) := RouteParts.output t.ds ++ Indexed.os (t.k-size t)
variable {R : Dir → Wd → Wd → Prop} (sys : Rules R)
variable {l r v : Wd} {c n m : Nat} {t : Part} {ts : List Part}
include sys
theorem pieceCost (f : ok t) (ts : List Part) : Packet R (piece t ts) (t.k+1) :=
  BinaryPacket.skip sys t.delay f (packet sys t.ds).1 (packet sys t.ds).2
    (numeric _ _) (echo (next t ts).2)
theorem homogeneous (h : Hom A v n c) : Packet R v n := by
  intro u l r k a x e
  induction n generalizing u v c a with
  | zero =>
    rw [h.zero] at e
    rw [Nat.zero_add] at x
    exact ⟨_,_,x,e⟩
  | succ n ih =>
    rw [show n+1+k=n+k+1 by omega] at x
    obtain ⟨_,_,f,z⟩ := spendB sys x e
    obtain ⟨_,_,g,y⟩ := spendA sys h z
    exact ih g f y
def width : List Part → Nat
 | [] => 0
 | t::ts => t.gap+((t.k+1)+width ts)
theorem portions (c : Nat) (ts : List Part) (f : ∀ t ∈ ts, ok t) :
    Packet R (rows c ts) (width ts) := by
  induction ts generalizing c with
  | nil => exact BinaryPacket.plain sys 0
  | cons t ts ih =>
    exact Packet.seq (homogeneous sys (spaceWeight t c))
      (Packet.seq (pieceCost sys (f t (by simp)) ts) (ih _ (fun j z => f _ (by simp [z]))))
theorem residual (f : ok t) : Packet R (post t) t.k := by
  have a : Packet R (post t) (size t + (t.k-size t)) :=
    Packet.seq (packet sys t.ds).1 (BinaryPacket.plain sys _)
  rw [Nat.add_sub_of_le f] at a
  assumption

theorem select (ts : List Part) (e : R C l (piece t ts ++ r)) :
    ∃ z b, Hom B z t.h b ∧ R A (z++g0::(pay t ++ l)) (post t ++ r) := by
  rw [post,List.append_assoc]
  exact BinaryPacket.select sys t.delay t.k (packet sys t.ds).1 (packet sys t.ds).2
    (h:=t.h) (numeric _ _) (echo (next t ts).2) e

/-- n is exactly the total width between the two slots. -/
theorem jump (f : ok t) (distance : t.h=t.k+n) (g : Packet R v n)
    (e : R C l (piece t ts ++ (v++r))) : R C (pay t ++ l) r := by
  obtain ⟨_,_,a,h⟩ := select sys ts e
  rw [distance] at a
  rw [← List.append_assoc] at h
  exact sys.left (i:=C) (w:=[]) (Packet.done (Packet.seq (residual sys f) g) a h)

/-- The three final literals. n is the remaining total bank width.
    The neutral payload uses a literal give 1. -/
theorem terminal (f : ok t) (neutral : t.ds=[]) (delay : t.delay=0)
    (distance : t.h=t.k+n+1+c) (small : c ≤ 1) (g : Packet R v n)
    (e : R C l (piece t ts ++ (v++(Indexed.os 3 ++ r)))) :
    R A l (Indexed.os (2-c) ++ r) := by
  obtain ⟨_,_,a,h⟩ := select sys ts e
  rw [distance, Nat.add_assoc (t.k+n) 1] at a
  rw [← List.append_assoc] at h
  obtain ⟨_,_,p,y⟩ := Packet.seq (residual sys f) g a h
  rw [show 3=1+c+(2-c) by omega,Stride.osAdd,List.append_assoc] at y
  have z := sys.left (i:=C) (w:=[]) (balance sys p (plainA _) y)
  rw [pay,neutral,delay] at z
  have u : R C (b0::give 1::l) (a0 :: (Indexed.os (1-c) ++ r)) := by
    rw [show 2-c=1+(1-c) by omega,Stride.osAdd,List.append_assoc] at z
    exact z
  have b := sys.right (i:=A) (w:=[]) (sys.left (i:=B) (w:=[]) (sys.peek (i:=A) (w:=[]) u))
  rw [show 2-c=1+(1-c) by omega,Stride.osAdd,List.append_assoc]
  exact (giveOut sys 1).left b

omit sys in
theorem distances (i j : Nat) (a : i < 50) (b : j < 7) :
    3*(50-i)+11*j-1=2+(3*(49-i)+11*j) ∧
    229=10+(11*(6-j)+153+11*j) ∧
    11*(7-j)+(if j=6 then 1 else 0)=10+11*(6-j)+1+(if j=6 then 1 else 0) := by
  split <;> omega
#print axioms jump
#print axioms terminal
#print axioms distances
end RouteHop
