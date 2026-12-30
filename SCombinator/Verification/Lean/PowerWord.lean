import Stride

/- The indices in Hom are the *two* weights, not a decoded program.
   The payload and both untouched suffixes are actual words of Head45.Term. -/
namespace PowerWord
open Head45 Head45.Term Return47 Routes60 Dir Indexed DoubleLog RestoreLog
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

inductive Hom (i : Dir) : Wd → Nat → Nat → Prop where
 | nil : Hom i [] 0 0
 | push {w r : Wd} {a b c d : Nat} :
   Hom i w a b → Hom i r c d →
   Hom i (op i w :: r) (a+b+1+c) (a+b+d)

variable {i : Dir} {v w l r s t : Wd} {a b c d n k : Nat}
theorem Hom.join (x : Hom i v a b) (y : Hom i w c d) :
    Hom i (v++w) (a+c) (b+d) := by
  induction x with
  | nil => simpa
  | push f _ _ ih => simpa only [List.cons_append, Nat.add_assoc] using Hom.push f ih

theorem Hom.zero (x : Hom i v 0 b) : v=[] := by
  generalize he : 0 = m at x
  cases x <;> first | rfl | omega

def Mass (i : Dir) (w : Wd) (n : Nat) := ∃ a b, Hom i w a b ∧ a+b=n
theorem Mass.join (x : Mass i v a) (y : Mass i w b) : Mass i (v++w) (a+b) := by
  obtain ⟨_,_,p,rfl⟩ := x
  obtain ⟨_,_,q,rfl⟩ := y
  exact ⟨_,_,p.join q,by omega⟩
theorem unitMass (i : Dir) : Mass i [op i []] 1 := ⟨_,_,.push .nil .nil,rfl⟩
theorem enclose (x : Mass i w n) : Mass i [op i w] (2*n+1) := by
  obtain ⟨_,_,p,rfl⟩ := x
  exact ⟨_,_,.push p .nil,by omega⟩

def digit (i : Dir) (w : Wd) (z : Bool) :=
  [op i w] ++ if z then [op i []] else []
theorem stepDigit (x : Mass i w n) (z : Bool) :
    Mass i (digit i w z) (2*n+1+z.toNat) := by
  cases z with
  | false => simpa [digit] using enclose x
  | true => exact (enclose x).join (unitMass i)
theorem bits (x : Mass i w n) (zs : List Bool) :
    Mass i (zs.foldl (digit i) w) ((zs.foldl (fun u z => 2*u+z.toNat) (n+1))-1) := by
  induction zs generalizing n w with
  | nil => simpa
  | cons z zs ih =>
    rw [List.foldl_cons, List.foldl_cons, show 2*(n+1)+z.toNat = 2*n+1+z.toNat+1 by omega]
    exact ih (stepDigit x z)

def mass (i : Dir) : Nat → Wd
 | 0 => []
 | n+1 => digit i (mass i (n/2)) (n%2 == 1)
theorem numeric (i : Dir) (n : Nat) : Mass i (mass i n) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [mass]; exact ⟨0,0,.nil,rfl⟩
    | succ n =>
      rw [mass]
      have h := stepDigit (ih (n/2) (by omega)) (n%2 == 1)
      have e : 2*(n/2)+1+(n%2 == 1).toNat = n+1 := by
        by_cases f : n%2=1
        · rw [show (n%2 == 1) = true from beq_iff_eq.mpr f]
          change 2*(n/2)+1+1 = n+1
          omega
        · rw [show (n%2 == 1) = false from beq_eq_false_iff_ne.mpr f]
          change 2*(n/2)+1+0 = n+1
          omega
      rwa [e] at h

/-- Only the three existing symbolic reductions are used. -/
structure Rules (R : Dir → Wd → Wd → Prop) : Prop where
 left : ∀ {i w l r}, R A (op i w::l) r → R i (w++l) (w++r)
 right : ∀ {i w l r}, R B l (op i w::r) → R i (w++l) (w++r)
 peek : ∀ {i w l r}, R C l (op i w::r) → R i (w++l) (w++op i w::r)

theorem walkRules (u p q : Term) : Rules (Walk u p q) :=
  ⟨fun h => takeA h,fun h => takeB h,fun h => see h⟩
theorem atRules (u p q : Term) : Rules (At u p q) :=
  ⟨fun h => Routes60.left h,fun h => rightStep h,fun h => retain h⟩

variable {R : Dir → Wd → Wd → Prop} (sys : Rules R)
include sys
theorem drainB (x : Hom B w a b) (h : R B l (w++r)) :
    ∃ v k, Hom B v b k ∧ R B (v++l) r := by
  induction x generalizing l r with
  | nil => exact ⟨[],0,.nil,h⟩
  | @push w t a b c d f _ iw it =>
    obtain ⟨v,k,g,z⟩ := iw (sys.right (w:=w) (i:=B) h)
    obtain ⟨s,j,u,y⟩ := it z
    refine ⟨s++(v++w),j+(k+b),?_,by rw [List.append_assoc,List.append_assoc]; exact y⟩
    rw [show a+b+d = d+(b+a) by omega]
    exact u.join (g.join f)

theorem drainA (x : Hom A w a b) (h : R A (w++l) r) :
    ∃ v k, Hom A v b k ∧ R A l (v++r) := by
  induction x generalizing l r with
  | nil => exact ⟨[],0,.nil,h⟩
  | @push w t a b c d f _ iw it =>
    obtain ⟨v,k,g,z⟩ := iw (sys.left (w:=w) (i:=A) h)
    obtain ⟨s,j,u,y⟩ := it z
    refine ⟨s++(v++w),j+(k+b),?_,by rw [List.append_assoc,List.append_assoc]; exact y⟩
    rw [show a+b+d = d+(b+a) by omega]
    exact u.join (g.join f)

theorem spendB (x : Hom B w (n+1) b) (h : R A (w++l) r) :
    ∃ v k, Hom B v n k ∧ R B (v++l) r := by
  generalize he : n+1 = m at x
  cases x with
  | nil => omega
  | @push w t a b c d f g =>
    obtain ⟨v,k,z,y⟩ := drainB sys f (sys.left (i:=B) (w:=w) h)
    refine ⟨v++(w++t),k+(b+d),?_,by rw [List.append_assoc,List.append_assoc]; exact y⟩
    rw [show n=b+(a+c) by omega]
    exact z.join (f.join g)

theorem spendA (x : Hom A w (n+1) b) (h : R B l (w++r)) :
    ∃ v k, Hom A v n k ∧ R A l (v++r) := by
  generalize he : n+1 = m at x
  cases x with
  | nil => omega
  | @push w t a b c d f g =>
    obtain ⟨v,k,z,y⟩ := drainA sys f (sys.right (i:=A) (w:=w) h)
    refine ⟨v++(w++t),k+(b+d),?_,by rw [List.append_assoc,List.append_assoc]; exact y⟩
    rw [show n=b+(a+c) by omega]
    exact z.join (f.join g)

theorem balance (x : Hom B v n a) (y : Hom A w n b) (h : R A (v++l) (w++r)) :
    R A l r := by
  induction n generalizing a b v w with
  | zero => rw [x.zero,y.zero] at h; exact h
  | succ n ih =>
    obtain ⟨_,_,f,z⟩ := spendB sys x h
    obtain ⟨_,_,g,u⟩ := spendA sys y z
    exact ih f g u
#print axioms balance
#print axioms bits
#print axioms numeric
#print axioms atRules
#print axioms walkRules
end PowerWord
