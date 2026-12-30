import PowerTiles
namespace BinaryPacket
open Head45 Head45.Term Return47 Routes60 Dir Indexed DoubleLog RestoreLog PowerWord
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {R : Dir → Wd → Wd → Prop}
variable {v w l r s t u P Q : Wd} {a b d n k h j m : Nat} {E : Term}

/-- Cost counts left b units. Both suffixes and the unused units are preserved. -/
def Packet (R : Dir → Wd → Wd → Prop) (P : Wd) (n : Nat) :=
  ∀ {w l r : Wd} {k a : Nat}, Hom B w (n+k) a → R A (w++l) (P++r) →
    ∃ z b, Hom B z k b ∧ R A (z++l) r
structure Emits (R : Dir → Wd → Wd → Prop) (E : Term) (P : Wd) : Prop where
  left : ∀ {l r}, R A (E::l) r → R A l (P++r)
  right : ∀ {l r}, R B l (E::r) → R A l (P++r)
theorem Packet.seq (p : Packet R P n) (q : Packet R Q m) : Packet R (P++Q) (n+m) := by
  intro w l r k a x e
  rw [List.append_assoc] at e
  rw [Nat.add_assoc] at x
  obtain ⟨_,_,u,g⟩ := p x e
  exact q u g
theorem Packet.done (p : Packet R P n) (x : Hom B w n a)
    (e : R A (w++l) (P++r)) : R A l r := by
  obtain ⟨_,_,u,g⟩ := p (k:=0) x e
  rw [u.zero] at g
  exact g

/-- Here d=r−1, so the first b after g is always literal. -/
def payload (d : Nat) (E : Term) := ls (d+1) ++ [E]
def spec (v : Wd) (d : Nat) (E : Term) := v ++ (g0 :: payload d E)
def tile (v w : Wd) (d n k : Nat) (E : Term) :=
  op B (spec v d E) :: (ls n ++ (w ++ Indexed.os (d+1+(k-n))))
variable (sys : Rules R)
include sys
theorem plain (n : Nat) : Packet R (Indexed.os n) n := fun h e => cutB sys h e
theorem giveOut (n : Nat) : Emits R (give n) (Indexed.os n) :=
  ⟨fun e => stripA sys n (sys.left (i:=A) (w:=Indexed.os n) e),
   fun e => stripA sys n (sys.right (i:=A) (w:=Indexed.os n) e)⟩

theorem first (d : Nat) (p : Packet R P n) (g : Emits R E P) (f : Mass B v (h+n+1))
    (e : R B (spec v d E ++ l) (spec v d E ++ r)) :
    ∃ z b, Hom B z h b ∧ R B (z++((g0::payload d E)++l)) r := by
  rw [spec,List.append_assoc,List.append_assoc] at e
  obtain ⟨z,b,q,y⟩ := installB sys f e
  have t := sys.right (i:=C) (w:=[]) y
  change R C _ (payload d E ++ r) at t
  rw [show payload d E ++ r = ls (d+1) ++ (E::r) by simp [payload]] at t
  have u := sys.peek (i:=B) (w:=[]) t
  have j := stripB sys (d+1) (r:=E::r) u
  rw [show h+n+1 = n+(h+1) by omega] at q
  obtain ⟨_,_,v,b⟩ := p q (g.right j)
  exact spendB sys v b

theorem pay (d : Nat) (g : Emits R E P) (f : Hom B v h a) (o : Hom A w (h+1) b)
    (e : R B (v ++ ((g0::payload d E)++l)) (w ++ (Indexed.os (d+1) ++ r))) :
    R A l (P++r) := by
  obtain ⟨_,_,t,u⟩ := spendA sys o e
  have z := sys.peek (i:=A) (w:=[]) (sys.left (i:=C) (w:=[]) (balance sys f t u))
  change R A (payload d E ++ l) _ at z
  rw [show payload d E ++ l = ls (d+1) ++ (E::l) by simp [payload]] at z
  exact g.left (balance sys (plainB (d+1)) (plainA (d+1)) (l:=E::l) z)

theorem read (d k : Nat) (p : Packet R P n) (g : Emits R E P)
    (f : Mass B v (h+n+1)) (o : Hom A w (h+1) b)
    (e : R B l (tile v w d n k E ++ r)) :
    R A l (P++(Indexed.os (k-n) ++ r)) := by
  rw [tile,List.cons_append,List.append_assoc,List.append_assoc,Stride.osAdd (d+1),
      List.append_assoc] at e
  obtain ⟨_,_,q,y⟩ := first sys d p g f (sys.right (i:=B) (w:=spec v d E) e)
  exact pay sys d g q o (stripB sys n y)

theorem select (d k : Nat) (p : Packet R P n) (g : Emits R E P)
    (f : Mass B v (h+n+1)) (o : Hom A w (h+1) b)
    (e : R C l (tile v w d n k E ++ r)) :
    ∃ z c, Hom B z h c ∧ R A (z++((g0::payload d E)++l)) (P++(Indexed.os (k-n)++r)) := by
  obtain ⟨z,c,q,y⟩ := first sys d p g f (sys.peek (i:=B) (w:=spec v d E) e)
  exact ⟨z,c,q,read sys d k p g f o y⟩

theorem skip (d : Nat) (hn : n ≤ k) (p : Packet R P n) (g : Emits R E P)
    (f : Mass B v (h+n+1)) (o : Hom A w (h+1) b) :
    Packet R (tile v w d n k E) (k+1) := by
  intro u l r m a x e
  rw [show k+1+m=(n+(k-n)+m)+1 by omega] at x
  obtain ⟨_,_,x,y⟩ := spendB sys x e
  have z := read sys d k p g f o y
  rw [← List.append_assoc] at z
  exact (p.seq (plain sys (k-n))) x z

theorem write (d k : Nat) (p : Packet R P n) (g : Emits R E P)
    (f : Mass B v (h+n+1)) (o : Hom A w (h+1) b) (stock : Hom A s (h+1) a)
    (e : R A (tile v w d n k E ++ l) (s ++ (Indexed.os (d+1)++r))) :
    ∃ z c, Hom A z b c ∧ R A l (z++r) := by
  rw [tile,List.cons_append,List.append_assoc,List.append_assoc] at e
  obtain ⟨_,_,q,y⟩ := first sys d p g f (sys.left (i:=B) (w:=spec v d E) e)
  have z := p.done (plainB n) (pay sys d g q stock y)
  obtain ⟨t,c,u,b⟩ := drainA sys o z
  exact ⟨t,c,u,stripA sys (d+1+(k-n)) b⟩

def inner (j : Stride.Digit) := tile (ls (2+j.val+1)) (Indexed.os 3) 0 j.val 2 (give j.val)
def nested (u : Nat) (j : Stride.Digit) := op A (Indexed.os (u+4) ++ inner j)
omit sys in
theorem plainMass (n : Nat) : Mass B (ls n) n := ⟨_,_,plainB n,rfl⟩
theorem innerCost (j : Stride.Digit) : Packet R (inner j) 3 :=
  skip sys 0 (by omega : j.val ≤ 2) (plain sys _) (giveOut sys _)
    (h:=2) (plainMass _) (plainA _)
theorem pushCost (u : Nat) (j : Stride.Digit) : Packet R (Indexed.os u ++ inner j) (u+3) :=
  Packet.seq (plain sys u) (innerCost sys j)
theorem innerWriter (u : Nat) (j : Stride.Digit)
    (e : R A ((Indexed.os (u+4) ++ inner j) ++ l) ((Indexed.os (u+4) ++ inner j) ++ r)) :
    R A l ((Indexed.os u ++ inner j) ++ r) := by
  rw [List.append_assoc,List.append_assoc] at e
  have z := stripA sys (u+4) e
  rw [show u+4 = 3+(1+u) by omega,Stride.osAdd,Stride.osAdd 1,List.append_assoc,
      List.append_assoc] at z
  obtain ⟨_,_,q,y⟩ := write sys 0 2 (plain sys j.val) (giveOut sys _) (h:=2)
    (plainMass _) (plainA 3) (plainA 3) z
  rw [q.zero] at y
  rw [List.append_assoc]
  exact y
theorem nestedOut (u : Nat) (j : Stride.Digit) :
    Emits R (nested u j) (Indexed.os u ++ inner j) :=
  ⟨fun h => innerWriter sys u j (sys.left (i:=A) (w:=Indexed.os (u+4) ++ inner j) h),
   fun h => innerWriter sys u j (sys.right (i:=A) (w:=Indexed.os (u+4) ++ inner j) h)⟩

theorem nestedSkip (d h : Nat) (z : Bool) (j : Stride.Digit) :
    Packet R (tile (mass B (h+(1+z.toNat+3)+1)) [op A (mass A h)] d
      (1+z.toNat+3) 5 (nested (1+z.toNat) j)) 6 :=
  skip sys d (by cases z <;> decide : 1+z.toNat+3 ≤ 5)
    (pushCost sys _ _) (nestedOut sys _ _) (numeric _ _) (rightUnit (numeric _ _))
#print axioms select
#print axioms write
#print axioms nestedOut
#print axioms nestedSkip
end BinaryPacket
