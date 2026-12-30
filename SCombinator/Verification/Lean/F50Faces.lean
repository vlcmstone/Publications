import F50Section

/- Ordered endpoints of a k-dimensional face.
   Each coordinate is stationary at 0, stationary at 1, or free (0 to 1).
   No decidable equality on physical trees and no expansion of a seed. -/
namespace Fixed50.Faces
open Bare Free
open Fixed50.Cube (Layout Mask Incl gap idle)
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

abbrev Pair := Mask × Mask
def put (i : Nat) (a b : Bool) (p : Pair) : Pair :=
  (Cube.write i a p.1,Cube.write i b p.2)
def splitAt (i : Nat) (p : Pair) := (p.1 i,p.2 i)
def sep (d : List Nat) (p q : Pair) := ∃ i ∈ d, splitAt i p ≠ splitAt i q
def succTest (P : Nat → Bool) := fun j => P (1+j)

def choices : List Nat → (Nat → Bool) → List Pair
  | [], P => if P 0 then [(idle,idle)] else []
  | i::d, P =>
      (choices d P).map (put i false false) ++
      ((choices d P).map (put i true true) ++
        (choices d (succTest P)).map (put i false true))

def number : Nat → (Nat → Bool) → Nat
  | 0, P => if P 0 then 1 else 0
  | k+1, P => number k P + (number k P + number k (succTest P))

variable {i : Nat} {d : List Nat} {P : Nat → Bool} {a b : Bool} {p q : Pair}

theorem size (d : List Nat) (P : Nat → Bool) :
    (choices d P).length=number d.length P := by
  induction d generalizing P with
  | nil => simp [choices,number]; split <;> rfl
  | cons i d ih => simp only [choices,List.length_append,List.length_map,ih,List.length_cons,number]

theorem same (p : Pair) (a b : Bool) (i : Nat) : splitAt i (put i a b p)=(a,b) := by
  simp [splitAt,put,Cube.write]

theorem other (p : Pair) (a b : Bool) {i j : Nat} (h : i ≠ j) :
    splitAt j (put i a b p)=splitAt j p := by simp [splitAt,put,Cube.write,h]

theorem separate (h : d.Nodup) (P : Nat → Bool) :
    (choices d P).Pairwise (sep d) := by
  induction d generalizing P with
  | nil => simp [choices]; split <;> simp
  | cons i d ih =>
    obtain ⟨off,tail⟩ := List.nodup_cons.mp h
    have copy (a b : Bool) (R : Nat → Bool) :
        ((choices d R).map (put i a b)).Pairwise (sep (i::d)) := by
      rw [List.pairwise_map]
      apply (ih tail R).imp
      rintro p q ⟨j,g,n⟩
      have m : i≠j := fun e => off (e.symm ▸ g)
      exact ⟨j,List.mem_cons_of_mem _ g,by rw [other _ _ _ m,other _ _ _ m]; exact n⟩
    rw [choices,List.pairwise_append,List.pairwise_append]
    refine ⟨copy _ _ _,⟨copy _ _ _,copy _ _ _,?_⟩,?_⟩
    · intro x r y t
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp r
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp t
      exact ⟨i,by simp,by simp [same]⟩
    · intro x r y t
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp r
      rcases List.mem_append.mp t with u|u
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp u
        exact ⟨i,by simp,by simp [same]⟩
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp u
        exact ⟨i,by simp,by simp [same]⟩

def good (d : List Nat) (P : Nat → Bool) (p : Pair) :=
  Incl d p.1 p.2 ∧ P (gap d p.1 p.2)=true

theorem congruent (h : ∀ j ∈ d, splitAt j p=splitAt j q) :
    good d P p ↔ good d P q := by
  have g : gap d p.1 p.2=gap d q.1 q.2 := by
    unfold gap
    have eq (j : Nat) (t : j ∈ d) : (!p.1 j && p.2 j) = (!q.1 j && q.2 j) := by
      have e := Prod.mk.inj (h j t)
      rw [e.1,e.2]
    rw [List.filter_congr eq]
  unfold good
  rw [g]
  apply and_congr_left
  intro _
  constructor
  · intro l j t
    have e := Prod.mk.inj (h j t)
    rw [← e.1,← e.2]
    exact l _ t
  · intro l j t
    have e := Prod.mk.inj (h j t)
    rw [e.1,e.2]
    exact l _ t

theorem head (i : Nat) (d : List Nat) (p : Pair) (P : Nat → Bool) :
    good (i::d) P p ↔
      (p.1 i=true → p.2 i=true) ∧
        good d (fun j => P ((if !p.1 i && p.2 i then 1 else 0)+j)) p := by
  rw [good,good,show i::d=[i]++d from rfl,Cube.gapBoth,Cube.inclBoth]
  cases a : p.1 i <;> cases b : p.2 i <;>
    simp [Incl,gap,a,b]

theorem branch (off : i ∉ d) (p : Pair) (a b : Bool) (P : Nat → Bool) :
    good (i::d) P (put i a b p) ↔
      (a=true → b=true) ∧ good d (fun j => P ((if !a && b then 1 else 0)+j)) p := by
  rw [head]
  have e := Prod.mk.inj (same p a b i)
  rw [e.1,e.2]
  exact and_congr Iff.rfl (congruent (fun j t => other p a b (fun h => off (h.symm ▸ t))))

theorem sound (h : d.Nodup) (r : p ∈ choices d P) : good d P p := by
  induction d generalizing p P with
  | nil =>
    by_cases v : P 0=true
    · simp [good,Incl,gap,v]
    · simp [choices,v] at r
  | cons i d ih =>
    obtain ⟨off,tail⟩ := List.nodup_cons.mp h
    rw [choices,List.mem_append,List.mem_append] at r
    rcases r with r|r|r
    · obtain ⟨a,t,rfl⟩ := List.mem_map.mp r
      rw [branch off]; simp only [Bool.not_false,Bool.true_and,Bool.false_eq_true,ite_false,Nat.zero_add]
      exact ⟨id,ih tail t⟩
    · obtain ⟨a,t,rfl⟩ := List.mem_map.mp r
      rw [branch off]; simp only [Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false,Nat.zero_add]
      exact ⟨id,ih tail t⟩
    · obtain ⟨a,t,rfl⟩ := List.mem_map.mp r
      rw [branch off]
      exact ⟨fun _ => rfl,ih tail t⟩

theorem full (d : List Nat) (p : Pair) (r : good d P p) :
    ∃ q ∈ choices d P, ∀ j ∈ d, splitAt j p=splitAt j q := by
  induction d generalizing P with
  | nil =>
    have t : P 0=true := r.2
    exact ⟨(idle,idle),by simp [choices,t],by simp⟩
  | cons i d ih =>
    rw [head] at r
    obtain ⟨q,t,u⟩ := ih r.2
    refine ⟨put i (p.1 i) (p.2 i) q,?_,?_⟩
    · rw [choices,List.mem_append,List.mem_append]
      obtain ⟨l,_⟩ := r
      cases a : p.1 i <;> cases b : p.2 i
      · left; apply List.mem_map.mpr
        exact ⟨q,by simpa [a,b] using t,rfl⟩
      · exact .inr (.inr (List.mem_map.mpr ⟨q,by simp [a,b] at t; exact t,rfl⟩))
      · rw [l a] at b; contradiction
      · exact .inr (.inl (List.mem_map.mpr ⟨q,by simpa [a,b] using t,rfl⟩))
    · intro j v
      by_cases e : i=j
      · subst j; exact (same q _ _ i).symm
      · rw [other _ _ _ e]
        exact u j ((List.mem_cons.mp v).resolve_left (Ne.symm e))

def endpoint (f : Mask → Tree) (p : Pair) : Tree × Tree := (f p.1,f p.2)
def interval (f : Mask → Tree) (d : List Nat) (P : Nat → Bool) (x : Tree × Tree) :=
  ∃ a b, Incl d a b ∧ P (gap d a b)=true ∧ (f a,f b)=x

theorem enumerate {x : Tree} {f : Mask → Tree} (l : Layout d x f) (h : d.Nodup)
    (P : Nat → Bool) :
    ∃ r : List (Tree × Tree), r.length=number d.length P ∧ r.Nodup ∧
      ∀ e, e ∈ r ↔ interval f d P e := by
  refine ⟨(choices d P).map (endpoint f),by rw [List.length_map,size],?_,?_⟩
  · rw [List.Nodup,List.pairwise_map]
    apply (separate h P).imp
    rintro a b ⟨i,g,n⟩ u
    have e := Prod.mk.inj u
    exact n (Prod.ext (l.reflect e.1 i g) (l.reflect e.2 i g))
  · intro e
    constructor
    · intro r
      obtain ⟨a,t,rfl⟩ := List.mem_map.mp r
      exact ⟨_,_,(sound h t).1,(sound h t).2,rfl⟩
    · rintro ⟨a,b,t,u,rfl⟩
      obtain ⟨q,r,g⟩ := full d (a,b) (P:=P) ⟨t,u⟩
      exact List.mem_map.mpr ⟨q,r,Prod.ext
        (l.ext (fun j k => (Prod.mk.inj (g j k)).1.symm))
        (l.ext (fun j k => (Prod.mk.inj (g j k)).2.symm))⟩

#print axioms Fixed50.Faces.size
#print axioms Fixed50.Faces.separate
#print axioms Fixed50.Faces.congruent
#print axioms Fixed50.Faces.sound
#print axioms Fixed50.Faces.full
#print axioms Fixed50.Faces.enumerate
end Fixed50.Faces
