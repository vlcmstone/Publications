import PowerWord
namespace PowerWord
open Head45 Head45.Term Return47 Routes60 Dir Indexed DoubleLog RestoreLog Stride
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
variable {v w l r s t : Wd} {a b c d n k h : Nat}

theorem plainA (n : Nat) : Hom A (Indexed.os n) n 0 := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [Indexed.os,List.replicate_succ, Nat.add_comm]
    have q := Hom.push .nil ih
    rw [Nat.zero_add] at q
    exact q
theorem plainB (n : Nat) : Hom B (ls n) n 0 := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [ls,List.replicate_succ, Nat.add_comm]
    have q := Hom.push .nil ih
    rw [Nat.zero_add] at q
    exact q
theorem rightUnit (f : Mass A w n) : Hom A [op A w] (n+1) n := by
  obtain ⟨_,_,p,rfl⟩ := f
  exact .push p .nil

def cargo (v : Wd) (j : Digit) := v ++ g0::U j
def tile (v w : Wd) (j : Digit) :=
  op B (cargo v j) :: (ls j.val ++ (w ++ Indexed.os (3-j.val)))
def compressed (h : Nat) (j : Digit) (last : Bool) :=
  tile (mass B (h+j.val+1)) (if last then Indexed.os (h+1) else [op A (mass A h)]) j

variable {R : Dir → Wd → Wd → Prop} (sys : Rules R)
include sys
theorem stripA (n : Nat) (e : R A (Indexed.os n ++ l) r) : R A l r := by
  induction n with
  | zero => exact e
  | succ n ih => exact ih (sys.left (i:=A) (w:=[]) e)
theorem stripB (n : Nat) (e : R B l (ls n ++ r)) : R B l r := by
  induction n with
  | zero => exact e
  | succ n ih => exact ih (sys.right (i:=B) (w:=[]) e)

theorem cutB (f : Hom B v (n+k) a) (e : R A (v++l) (Indexed.os n ++ r)) :
    ∃ z b, Hom B z k b ∧ R A (z++l) r := by
  induction n generalizing a v with
  | zero => rw [Nat.zero_add] at f; exact ⟨v,a,f,e⟩
  | succ n ih =>
    rw [Nat.succ_add] at f
    obtain ⟨_,_,g,u⟩ := spendB sys f e
    exact ih g (sys.right (i:=A) (w:=[]) u)

theorem installB (f : Mass B v n) (e : R B (v++l) (v++r)) :
    ∃ z b, Hom B z n b ∧ R B (z++l) r := by
  obtain ⟨a,b,x,rfl⟩ := f
  obtain ⟨t,k,g,u⟩ := drainB sys x e
  rw [Nat.add_comm]
  exact ⟨t++v,_,g.join x,by rw [List.append_assoc]; exact u⟩
theorem installA (f : Mass A v n) (e : R A (v++l) (v++r)) :
    ∃ z b, Hom A z n b ∧ R A l (z++r) := by
  obtain ⟨a,b,x,rfl⟩ := f
  obtain ⟨t,k,g,u⟩ := drainA sys x e
  rw [Nat.add_comm]
  exact ⟨t++v,_,g.join x,by rw [List.append_assoc]; exact u⟩

theorem mirror (j : Digit) (f : Mass B v (h+j.val+1))
    (e : R B (cargo v j ++ l) (cargo v j ++ r)) :
    ∃ z b, Hom B z h b ∧ R B (z++(g0::U j ++ l)) r := by
  rw [cargo,List.append_assoc,List.append_assoc] at e
  obtain ⟨z,b,q,u⟩ := installB sys f e
  have a := sys.right (i:=C) (w:=[]) u
  have c := sys.peek (i:=B) (w:=[]) a
  have d := sys.right (i:=B) (w:=[]) c
  have k := stripA sys j.val (sys.right (i:=A) (w:=Indexed.os j.val) d)
  rw [show h+j.val+1 = j.val+(h+1) by omega] at q
  obtain ⟨_,_,p,y⟩ := cutB sys q k
  exact spendB sys p y

/-- The guarded peek below has a literal a0 in front. -/
theorem finishCore (j : Digit) (e : R A ((g0::U j)++l) (a0::r)) :
    R A l (Indexed.os j.val ++ r) := by
  have a := sys.left (i:=C) (w:=[]) e
  have c := sys.peek (i:=A) (w:=[]) a
  have y := sys.right (i:=A) (w:=[]) (sys.left (i:=B) (w:=[]) c)
  exact stripA sys j.val (sys.left (i:=A) (w:=Indexed.os j.val) y)

theorem pay (j : Digit) (f : Hom B v h a) (g : Hom A w (h+1) b)
    (e : R B (v ++ ((g0::U j)++l)) (w ++ a0::r)) :
    R A l (Indexed.os j.val ++ r) := by
  obtain ⟨_,_,z,u⟩ := spendA sys g e
  exact finishCore sys j (balance sys f z u)

theorem once (j : Digit) (f : Mass B v (h+j.val+1)) (g : Hom A w (h+1) b)
    (e : R B l (tile v w j ++ r)) :
    R A l (Indexed.os 2 ++ r) := by
  rw [tile,List.cons_append,List.append_assoc,List.append_assoc] at e
  obtain ⟨_,_,p,u⟩ := mirror sys j f (sys.right (i:=B) (w:=cargo v j) e)
  have z := stripB sys j.val u
  rw [show 3-j.val = (2-j.val)+1 by omega] at z
  have y := pay sys j p g (r:=Indexed.os (2-j.val) ++ r) z
  rw [← List.append_assoc,← osAdd,show j.val+(2-j.val)=2 by omega] at y
  exact y

theorem twice (j : Digit) (f : Mass B v (h+j.val+1)) (g : Hom A w (h+1) b)
    (e : R C l (tile v w j ++ r)) :
    ∃ z k, Hom B z h k ∧ R A (z++((g0::U j)++l)) (Indexed.os 2 ++ r) := by
  obtain ⟨z,k,p,u⟩ := mirror sys j f (sys.peek (i:=B) (w:=cargo v j) e)
  exact ⟨z,k,p,once sys j f g u⟩

/-- Writing an interior row leaves the echo h on the right, while the
    final literal row leaves no echo. The suffix r stays untouched. -/
theorem writeTile (j : Digit) (f : Mass B v (h+j.val+1)) (g : Hom A w (h+1) b)
    (p : Hom A s (h+1) a) (e : R A (tile v w j ++ l) (s ++ a0::r)) :
    ∃ z k, Hom A z b k ∧ R A l (z++r) := by
  rw [tile,List.cons_append,List.append_assoc,List.append_assoc] at e
  obtain ⟨_,_,q,u⟩ := mirror sys j f (sys.left (i:=B) (w:=cargo v j) e)
  have z := balance sys (plainB j.val) (plainA j.val) (pay sys j q p u)
  obtain ⟨t,k,y,d⟩ := drainA sys g z
  exact ⟨t,k,y,stripA sys (3-j.val) d⟩

#print axioms once
#print axioms twice
#print axioms writeTile
end PowerWord
