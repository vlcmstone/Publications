import F50Remember

/- Enumerate descriptions, not potentially infinite histories. Finite
   sets are presented as lists. Repeated entries only enlarge the bound. -/
namespace Fixed50.Histories
open Bare Bare.Tree Relay Free
open Fixed50.Returns (pair call)
open Fixed50.Horizon (fifth tiny)
open Contract (chain)
open Relay.Fibre (Live)
open Growth (leaves)
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {a b x y : Tree} {p q l r : List Tree} {i j : Nat} {Q : Type}

def words (L : List Tree) : Nat → List (List Tree)
  | 0 => [[]]
  | n+1 => [] :: L.flatMap (fun x => (words L n).map (List.cons x))

theorem wordsAll (L : List Tree) (i : Nat) (u : p ⊆ L) (v : p.length ≤ i) :
    p ∈ words L i := by
  induction i generalizing p with
  | zero =>
    cases p with
    | nil => simp [words]
    | cons => simp at v
  | succ i ih =>
    cases p with
    | nil => simp [words]
    | cons x p =>
      obtain ⟨e,g⟩ := List.cons_subset.mp u
      rw [words]
      exact List.mem_cons.mpr (.inr (List.mem_flatMap.mpr
        ⟨x,e,List.mem_map.mpr ⟨p,ih g (Nat.le_of_succ_le_succ v),rfl⟩⟩))

variable [DecidableEq Q]

def endos (E : List Q) : List Q → List (Q → Q)
  | [] => [id]
  | x::r => E.flatMap (fun y =>
      (endos E r).map (fun f z => if z=x then y else f z))

theorem mapsOn (E : List Q) (h : ∀ x, x ∈ E) (g : Q → Q) (l : List Q) :
    ∃ f ∈ endos E l, ∀ x ∈ l, f x=g x := by
  induction l with
  | nil => exact ⟨id,by simp [endos],by simp⟩
  | cons x l ih =>
    obtain ⟨f,b,d⟩ := ih
    refine ⟨fun z => if z=x then g x else f z,?_,?_⟩
    · rw [endos]
      exact List.mem_flatMap.mpr ⟨g x,h _,List.mem_map.mpr ⟨f,b,rfl⟩⟩
    · intro z t
      by_cases k : z=x
      · subst z; simp
      · simp only [ite_eq_right k]
        exact d z ((List.mem_cons.mp t).resolve_left k)

theorem mapsAll (E : List Q) (h : ∀ x, x ∈ E) (g : Q → Q) :
    g ∈ endos E E := by
  obtain ⟨f,a,b⟩ := mapsOn E h g E
  have t : f=g := funext (fun z => b z (h z))
  exact t ▸ a

abbrev Pattern (Q : Type) := List Tree × List Tree × (Q → Q)
def patterns (L : List Tree) (E : List Q) : List (Pattern Q) :=
  (words L 2).flatMap fun p =>
    (words L 6).flatMap fun q => (endos E E).map fun f => (p,q,f)
def decode (A : Reader Q) (k : Nat) (u : Pattern Q) : Trace Q :=
  code A u.2.2 (chain S (pad u.1 k u.2.1))

def atlas (A : Reader Q) (L : List Tree) (E : List Q) (N : Nat) : List (Trace Q) :=
  (List.range (N+1)).flatMap fun k => (patterns L E).map (decode A k)

theorem covered (A : Reader Q) (E : List Q) (h : ∀ x, x ∈ E)
    {L : List Tree} (u : l ⊆ L) (v : l.length ≤ i) :
    seen A (chain S l) ∈ atlas A L E i := by
  obtain ⟨p,k,q,r,e,f,g,a,b,d,t⟩ := pieces l
  have y := wordsAll L 2 (List.Subset.trans a u) f
  have z := wordsAll L 6 (List.Subset.trans b u) g
  have m : (p,q,acts A r) ∈ patterns L E :=
    List.mem_flatMap.mpr ⟨p,y,List.mem_flatMap.mpr
      ⟨q,z,List.mem_map.mpr ⟨_,mapsAll E h (acts A r),rfl⟩⟩⟩
  apply List.mem_flatMap.mpr
  refine ⟨k,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨_,m,?_⟩⟩
  rw [e,← Growth.cat]
  exact (suffix A _ r t).symm

theorem sizeMap {α β γ : Type} (f : α → β → γ) (a : List α) (b : List β) :
    (a.flatMap fun i => b.map (f i)).length = a.length * b.length := by
  induction a with
  | nil => simp
  | cons x a ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul]
    exact Nat.add_comm _ _

theorem entries (A : Reader Q) (L : List Tree) (E : List Q) (i : Nat) :
    (atlas A L E i).length = (i+1) * (patterns L E).length := by
  rw [atlas,sizeMap,List.length_range]

#print axioms Fixed50.Histories.wordsAll
#print axioms Fixed50.Histories.mapsOn
#print axioms Fixed50.Histories.mapsAll
#print axioms Fixed50.Histories.covered
#print axioms Fixed50.Histories.sizeMap
#print axioms Fixed50.Histories.entries
end Fixed50.Histories
