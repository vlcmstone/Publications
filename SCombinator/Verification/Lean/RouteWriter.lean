import RouteParts
namespace RouteWriter
open Head45 Head45.Term Routes60 Dir Indexed DoubleLog RestoreLog PowerWord
open BinaryPacket RouteParts
set_option maxHeartbeats 3200000
set_option maxRecDepth 11000
structure Part where
  gap : Nat
  h : Nat
  delay : Nat
  k : Nat
  ds : List Stride.Digit

def out (t : Part) : List Part → Nat
 | [] => 0
 | u::_ => min t.h (u.h+1)
def carry (t : Part) (c : Nat) := min (t.gap-1) (t.h+1-c)
def need (t : Part) (c : Nat) := t.h+1-c-carry t c
def space (t : Part) (c : Nat) :=
   if t.gap=0 then [] else RouteParts.tail (t.gap-1) (carry t c)
theorem spaceWeight (t : Part) (c : Nat) : Hom A (space t c) t.gap (carry t c) := by
  unfold space
  split
  · rename_i h; rw [carry,h]; exact .nil
  · have g := echo (show carry t c ≤ t.gap-1 from Nat.min_le_left _ _)
    rw [show t.gap-1+1=t.gap by omega] at g
    exact g
def piece (t : Part) (v : List Part) :=
  let n := 1+3*t.ds.length
  tile (mass B (t.h+n+1)) (RouteParts.tail t.h (out t v)) t.delay n t.k (op A (emission t.ds))
def rows : Nat → List Part → Wd
 | _,[] => []
 | c,t::ts => space t c ++ (piece t ts ++ rows (out t ts) ts)
def front : Nat → List Part → Nat
 | _,[] => 0
 | c,t::_ => need t c
def pad : List Part → Nat
 | [] => 0
 | t::ts => t.delay+1+(front (out t ts) ts + pad ts)
def fits (c : Nat) : List Part → Prop
 | [] => c=0
 | t::_ => c ≤ t.h+1
theorem next (t : Part) (ts : List Part) : fits (out t ts) ts ∧ out t ts ≤ t.h := by
  cases ts
  · exact ⟨rfl,Nat.zero_le _⟩
  · exact ⟨Nat.min_le_right _ _,Nat.min_le_left _ _⟩

variable {R : Dir → Wd → Wd → Prop} (sys : Rules R)
variable {l r v : Wd} {c b : Nat}
include sys
theorem writeAll (ts : List Part) (ok : fits c ts) (f : Hom A v (c+front c ts) b)
   (e : R A (rows c ts ++ l) (v ++ (Indexed.os (pad ts) ++ r))) : R A l r := by
  induction ts generalizing c v b with
  | nil =>
    change c=0 at ok
    rw [ok,front] at f
    rw [f.zero] at e
    exact e
  | cons t ts ih =>
    rw [rows,List.append_assoc,List.append_assoc,pad,Stride.osAdd (t.delay+1),
        Stride.osAdd (front _ ts),List.append_assoc,List.append_assoc] at e
    obtain ⟨w,d,x,u⟩ := drainA sys (spaceWeight t c) e
    have j := x.join f
    change c ≤ t.h+1 at ok
    have a : carry t c + (c+front c (t::ts)) = t.h+1 := by
      rw [front,need,carry]; omega
    rw [a] at j
    rw [← List.append_assoc w v] at u
    obtain ⟨z,k,h,y⟩ := BinaryPacket.write sys t.delay t.k
      (packet sys t.ds).1 (packet sys t.ds).2 (h:=t.h)
      (numeric _ _) (echo (next t ts).2) j u
    apply ih (next t ts).1 (h.join (plainA _))
    rw [List.append_assoc]; exact y

def body (a : List Part) := mass A (front 0 a) ++ (Indexed.os (pad a) ++ rows 0 a)
theorem writer (a : List Part) (e : R A (body a ++ l) (body a ++ r)) :
    R A l (rows 0 a ++ r) := by
  simp only [body,List.append_assoc] at e
  obtain ⟨_,_,g,u⟩ := installA sys (numeric A (front 0 a)) e
  rw [← Nat.zero_add (front 0 a)] at g
  exact writeAll sys a (c:=0) (by cases a; exact rfl; exact Nat.zero_le _) g (stripA sys _ u)

open BinaryRoute
omit sys in
theorem uniform (a : List Part) :
    ∃ b c, ∀ x : Term, State (op A (body a) ⬝ x) x x b c A [] (rows 0 a) := by
  let z := body a
  let R := Reach A z z
  have e : R A (z++[]) (z++[]) := by simp only [List.append_nil]; exact ⟨_,_,.nil⟩
  have sys := reachRules A z z
  have d := writer sys a (l:=[]) (r:=[]) e
  rw [List.append_nil] at d
  obtain ⟨k,f,v⟩ := d
  refine ⟨0+18*k,(0+6*z.length+25)+f+k*(0+18*k),fun x => ?_⟩
  have t : Within 0 (op A (body a) ⬝ x) (op A z) x :=
    ⟨0,by decide,fun _ => ⟨_,rfl⟩⟩
  have s := BinaryRoute.act t (l:=[]) (r:=[]) (p:=x) (q:=x) (n:=0)
    (Pass.id _ _ _) (Pass.id _ _ _)
  rw [List.append_nil] at s
  exact v.run s

#print axioms writeAll
#print axioms uniform
end RouteWriter
