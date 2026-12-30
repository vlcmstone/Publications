import F50Cube

/- Enumerate, without a quotient on syntax, the vertices of a prepared
   layout. The coordinates refer to occurrences, even for equal factors. -/
namespace Fixed50.Cube
open Bare Bare.Tree Free
open LeftmostH (Step)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {x : Tree} {d e : List Nat} {f : Mask → Tree} {a b : Mask} {j : Nat}

def write (i : Nat) (v : Bool) (a : Mask) : Mask := fun j => if i=j then v else a j
def separate (d : List Nat) (a b : Mask) := ∃ i ∈ d, a i≠b i
def masks : List Nat → List Mask
  | [] => [idle]
  | i::d => (masks d).map (write i false) ++ (masks d).map (write i true)

theorem power (d : List Nat) : (masks d).length=2^d.length := by
  induction d with
  | nil => rfl
  | cons i d ih => simp [masks,ih,Nat.pow_succ,Nat.mul_two]

theorem separated (h : d.Nodup) : (masks d).Pairwise (separate d) := by
  induction d with
  | nil => simp [masks]
  | cons i d ih =>
    obtain ⟨off,tail⟩ := List.nodup_cons.mp h
    have copy (v : Bool) :
        ((masks d).map (write i v)).Pairwise (separate (i::d)) := by
      rw [List.pairwise_map]
      apply (ih tail).imp
      rintro a b ⟨j,g,n⟩
      have m : i≠j := fun e => off (e.symm ▸ g)
      exact ⟨j,List.mem_cons_of_mem _ g,by simpa [write,m] using n⟩
    rw [masks,List.pairwise_append]
    refine ⟨copy false,copy true,?_⟩
    intro a u b v
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp u
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp v
    exact ⟨i,by simp,by simp [write]⟩

theorem full (d : List Nat) (a : Mask) : ∃ b ∈ masks d, ∀ i ∈ d, a i=b i := by
  induction d with
  | nil => exact ⟨idle,by simp [masks],by simp⟩
  | cons i d ih =>
    obtain ⟨b,h,g⟩ := ih
    refine ⟨write i (a i) b,?_,?_⟩
    · rw [masks,List.mem_append]
      cases a i
      · exact .inl (List.mem_map.mpr ⟨_,h,rfl⟩)
      · exact .inr (List.mem_map.mpr ⟨_,h,rfl⟩)
    · intro j k
      by_cases e : i=j
      · simp [write,e]
      · have u := (List.mem_cons.mp k).resolve_left (Ne.symm e)
        simp [write,e,g j u]

theorem vertices (l : Layout d x f) (h : d.Nodup) :
    ∃ vs : List Tree, vs.length=2^d.length ∧ vs.Nodup ∧
      (∀ y, y ∈ vs ↔ ∃ a, f a=y) ∧ ∀ y ∈ vs, Path x y := by
  have all (y : Tree) : y ∈ (masks d).map f ↔ ∃ a, f a=y := by
    constructor
    · intro m
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
      exact ⟨a,rfl⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨b,u,v⟩ := full d a
      exact List.mem_map.mpr ⟨b,u,(l.ext v).symm⟩
  refine ⟨(masks d).map f,by rw [List.length_map,power],?_,all,?_⟩
  · rw [List.Nodup,List.pairwise_map]
    apply (separated h).imp
    rintro a b ⟨i,g,n⟩ h
    exact n (l.reflect h _ g)
  · intro y k
    obtain ⟨a,rfl⟩ := (all y).mp k
    exact l.access a

def publish (s : List Nat) (a : Mask) : Mask := fun i => a i || decide (i ∈ s)
theorem once (a : Mask) (i : Nat) (s : List Nat) :
    publish (i::s) a = publish s (write i true a) := by
  funext j
  by_cases e : i=j
  · simp [write,publish,e]
  · simp [write,publish,e,Ne.symm e]
theorem unchanged (h : j ∉ d) (a : Mask) : gap d a (write j true a)=0 := by
  induction d with
  | nil => rfl
  | cons i d ih =>
    simp only [List.mem_cons,not_or] at h
    rw [show i::d=[i]++d from rfl,gapBoth,ih h.2]
    cases e : a i <;> simp [gap,write,h.1,e]

theorem single (h : d.Nodup) (k : j ∈ d) (z : a j=false) : gap d a (write j true a)=1 := by
  induction d with
  | nil => contradiction
  | cons i d ih =>
    obtain ⟨n,t⟩ := List.nodup_cons.mp h
    rw [show i::d=[i]++d from rfl,gapBoth]
    rcases List.mem_cons.mp k with rfl|u
    · rw [unchanged n]; simp [gap,write,z]
    · have ne : j≠i := fun e => n (e ▸ u)
      rw [ih t u]
      cases v : a i <;> simp [gap,write,ne,v]

theorem edge (l : Layout d x f) (h : d.Nodup) (k : j ∈ d) (z : a j=false) :
    Step (f a) (f (write j true a)) := by
  have p := l.upper (a:=a) (b:=write j true a) (by intro i _ u; simp [write,u])
  rw [single h k z] at p
  cases p with
  | go e q => cases q; exact e

theorem permute (l : Layout d x f) (h : d.Nodup) (s : List Nat) (g : s.Nodup)
    (u : ∀ i ∈ s, i ∈ d ∧ a i=false) : Cost s.length (f a) (f (publish s a)) := by
  induction s generalizing a with
  | nil =>
    have e : publish [] a=a := by funext i; simp [publish]
    rw [e];exact .nil _
  | cons i s ih =>
    obtain ⟨n,t⟩ := List.nodup_cons.mp g
    obtain ⟨k,z⟩ := u i (by simp)
    rw [once,List.length_cons]
    refine .go (edge l h k z) (ih t ?_)
    intro j r
    have e : i≠j := fun m => n (m.symm ▸ r)
    obtain ⟨b,c⟩ := u j (List.mem_cons_of_mem _ r)
    exact ⟨b,by simp [write,e,c]⟩

theorem prefix_section (l : Layout d x f) (s t : List Nat) :
    Path (f (publish s idle)) (f (publish t idle)) ↔ ∀ i ∈ d, i ∈ s → i ∈ t := by
  rw [l.order]
  simp [Incl,publish,idle]

theorem concurrent (f : Mask → Tree) (a : Mask) {s t : List Nat} (h : s.Perm t) :
    f (publish s a)=f (publish t a) := by
  apply congrArg f
  funext i
  simp [publish,h.mem_iff]

#print axioms Fixed50.Cube.separated
#print axioms Fixed50.Cube.vertices
#print axioms Fixed50.Cube.edge
#print axioms Fixed50.Cube.permute
#print axioms Fixed50.Cube.prefix_section
#print axioms Fixed50.Cube.concurrent
end Fixed50.Cube
