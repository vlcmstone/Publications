import Avoid
namespace Pack
open Stride Head45
set_option maxHeartbeats 3000000
variable {d m : Nat}
def point (c : Store m) (t : Nat) : Store m := fun i =>
 let a := initial m i
 if a ≤ c i then min (a+t) (c i) else max (a-t) (c i)
def direct (c : Store m) : Nat → List (Update m)
 | 0 => []
 | t+1 => (fun i => if point c t i < c i then 2 else if point c t i > c i then 0 else 1) :: direct c t
theorem model (c : Store m) (t : Nat) : Models (point c t) (direct c t) := by
 induction t with
 | zero =>
   have e : point c 0 = initial m := by funext i; simp [point]; split <;> omega
   rw [e]; exact init m
 | succ t ih =>
   apply update ih
   intro i
   simp only [point]
   split <;> split <;> simp_all <;> first | omega | (split <;> simp <;> omega)

inductive Rewrite (p : Fin m → Fin d) : List (Update d) → List (Update m) → Prop where
 | keep (w) : Rewrite p w (w.map fun v => v ∘ p)
 | merge (v w : Update d) (u : Update m)
    (e : ∀ i, (v (p i)).val + (w (p i)).val = (u i).val+1) : Rewrite p [v,w] [u]
inductive Packed (p : Fin m → Fin d) : Table d → Table m → Prop where
 | nil : Packed p [] []
 | row {x y r s} (i : Fin m) : Rewrite p x y → Packed p r s →
   Packed p ((p i,x)::r) ((i,y)::s)

variable {p : Fin m → Fin d} {r : Table d} {s : Table m} {x : List (Update d)} {y : List (Update m)}
theorem preserves (h : Rewrite p x y) {a b} (g : Changes a x b) : Changes (a ∘ p) y (b ∘ p) := by
 cases h with
 | keep =>
   induction g with
   | nil => exact .nil _
   | cons _ e ih => exact .cons ih (fun i => e (p i))
 | merge v w u e =>
   cases g with
   | cons t e₁ =>
     cases t with
     | cons t e₂ =>
       cases t
       apply Changes.cons (.nil _)
       intro i
       have := e i
       have f := e₁ (p i)
       have k := e₂ (p i)
       simp only [Function.comp_apply]; omega

theorem lookup (h : Packed p r s) (a : Store d) :
 (choose a r = none ∧ choose (a ∘ p) s = none) ∨
 ∃ x y, choose a r = some x ∧ choose (a ∘ p) s = some y ∧ Rewrite p x y := by
 induction h with
 | nil => exact .inl ⟨rfl,rfl⟩
 | row i e _ ih =>
   by_cases f : a (p i)=0
   · exact .inr ⟨_,_,by simp [choose,f],by simp [choose,f],e⟩
   · simpa only [choose,Function.comp_apply,ite_eq_right f] using ih

def seed (s : Table m) (a : Store m) (t : Nat) := Bare.strip (Stride.encode s (direct a t))
theorem compact (h : Packed p r s) {a : Nat → Store d} (g : Legal r a)
 (t : Nat) (dist : ∀ i, initial m i ≤ a 0 (p i) + t ∧ a 0 (p i) ≤ initial m i + t) :
 (∃ i, choose (a i) r = none) ↔
 ∃ k y, Bare.orbit (seed s (a 0 ∘ p) t) k = some y ∧ Bare.D y = .yes := by
 have l : Legal s (fun i => a i ∘ p) := by
   intro i w e
   rcases lookup h (a i) with b|⟨x,y,u,v,f⟩
   · rw [b.2] at e; contradiction
   rw [v] at e; cases e
   exact preserves f (g i x u)
 have b := model (a 0 ∘ p) t
 have same : point (a 0 ∘ p) t = a 0 ∘ p := by
   funext i
   have := dist i
   simp [point]; split <;> omega
 rw [same] at b
 rw [← Bare.same,seed,Bare.inv (Stride.encode s (direct (a 0 ∘ p) t)) (Seal145.pure _),exactOrbit b l]
 apply exists_congr
 intro i
 rcases lookup h (a i) with u|⟨x,y,u,v,_⟩
 · simp [u.1,u.2]
 · simp [u,v]
#print axioms compact

def fuse (p : Fin m → Fin d) (x : List (Update d)) : List (Update m) :=
 let plain := x.map fun v => v ∘ p
 match x with
 | [v,w] =>
   let z := fun i => (v (p i)).val + (w (p i)).val
   if h : ∀ i, 1 ≤ z i ∧ z i ≤ 3 then
     [fun i => ⟨z i-1,by have := h i; omega⟩]
   else plain
 | _ => plain
theorem fused (p : Fin m → Fin d) (x : List (Update d)) : Rewrite p x (fuse p x) := by
 unfold fuse
 simp only
 split
 · split
   · rename_i h
     apply Rewrite.merge
     intro i
     have := h i
     simp only
     omega
   · exact .keep _
 · exact .keep _

def packRows (p : Fin m → Fin d) (r : Table d) :=
 (List.finRange m).zipWith (fun i a => (i,fuse p a.2)) r
def keys (r : Table d) (i : Fin r.length) := (r.get i).1
def listRows (p : Fin m → Fin d) (r : Table d) (l : List (Fin m)) :=
 l.zipWith (fun i a => (i,fuse p a.2)) r
theorem listing (p : Fin m → Fin d) (r : Table d) (l : List (Fin m))
 (e : l.map p = r.map Prod.fst) : Packed p r (listRows p r l) := by
 induction r generalizing l with
 | nil => cases l <;> simp_all [listRows,Packed.nil]
 | cons x r ih =>
   obtain ⟨k,w⟩ := x
   cases l with
   | nil => simp at e
   | cons i l =>
     simp at e
     rw [← e.1]
     exact .row i (fused _ _) (ih l e.2)
theorem packed (r : Table d) : Packed (keys r) r (packRows (keys r) r) := by
 apply listing
 apply List.ext_getElem
 · simp
 · intro i a b
   simp [keys]
def diff (a b : Nat) := (a-b)+(b-a)
def distance (c : Store m) : Nat :=
 ((List.finRange m).map fun i => diff (initial m i) (c i)).foldr max 0
theorem enough (c : Store m) (i : Fin m) :
 initial m i ≤ c i + distance c ∧ c i ≤ initial m i + distance c := by
 have b (x : Nat) (l : List Nat) (h : x ∈ l) : x ≤ l.foldr max 0 := by
   induction l with
   | nil => contradiction
   | cons a l ih =>
     simp only [List.mem_cons] at h
     rw [List.foldr_cons]
     rcases h with rfl|g
     · exact Nat.le_max_left _ _
     exact Nat.le_trans (ih g) (Nat.le_max_right _ _)
 have z : diff (initial m i) (c i) ≤ distance c := b _ _ (List.mem_map.mpr ⟨i,by simp,rfl⟩)
 unfold diff at z
 omega
open Stride.RM
variable {n k : Nat}
def small (P : Program n k) (a : Conf n k) :=
 let r := program P
 let p := keys r
 seed (packRows p r) (view P a ∘ p) (distance (view P a ∘ p))
theorem rm (P : Program n k) (a : Conf n k) :
 Halts P a ↔ ∃ i y, Bare.orbit (small P a) i = some y ∧ Bare.D y = .yes := by
 have z := compact (packed (program P)) (legal P a) _ (enough (view P a ∘ keys (program P)))
 exact (exists_congr (fun i => (terminal P (run P a i)).symm)).trans z
#print axioms rm
end Pack