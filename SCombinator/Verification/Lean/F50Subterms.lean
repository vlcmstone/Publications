import F50Constants

/- Distinct, ordered, rooted subtrees. Hashing and pointer identity
   do not enter this definition of the size under maximal sharing. -/
namespace Fixed50.Sharing
open Bare Bare.Tree Relay Physical
open Relay.Input (A B G U I op D3 load cell)
open OutputGuard (T)
noncomputable section
open scoped Classical
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
variable {x y t a b : Tree} {d : Nat}

def pieces : Tree → Finset Tree
  | S => {S}
  | app f z => insert (app f z) (pieces f ∪ pieces z)
def size (t : Tree) := (pieces t).card
def Under (x y : Tree) := pieces x ⊆ pieces y

theorem same (t : Tree) : Under t t := fun _ h => h
theorem Under.trans (p : Under x y) (q : Under y t) : Under x t := fun _ h => q (p h)
theorem Under.left (p : Under x y) (t : Tree) : Under x (app y t) := by
  intro u h
  rw [pieces]
  exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (.inl (p h)))
theorem Under.right (p : Under x y) (t : Tree) : Under x (app t y) := by
  intro u h
  rw [pieces]
  exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (.inr (p h)))
theorem Under.triple (p : Under (D3 x) y) : Under x y :=
  ((((same x).right S).right S).right S).trans p

theorem inner (a : Tree) (l : List Tree) : Under a (I a l) := by
  induction l with
  | nil => exact same _
  | cons h t ih => exact ((ih.right S).right S).left h

theorem arg (a : Tree) {l : List Tree} (p : x ∈ l) : Under x (I a l) := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    rcases List.mem_cons.mp p with rfl|e
    · exact (same _).right _
    · exact (((ih e).right S).right S).left _

theorem carry (a : Tree) (l : List Tree) : Under a (op a l) := by
  induction l generalizing a with
  | nil => exact same _
  | cons b l ih =>
    exact (inner a [S,T,D3 b]).trans (ih _)

theorem field (a : Tree) {l : List Tree} (p : x ∈ l) : Under (D3 x) (op a l) := by
  induction l generalizing a with
  | nil => contradiction
  | cons b l ih =>
    change Under _ (op (I a [S,T,D3 b]) l)
    rcases List.mem_cons.mp p with e|e
    · subst x
      exact (arg a (show D3 b ∈ [S,T,D3 b] by simp)).trans (carry _ l)
    · exact ih _ e

theorem bottom (l : List Tree) (t : Tree) : Under t (load l t) := by
  induction l with
  | nil => exact same _
  | cons a l ih => exact ((ih.right S).right T).right (D3 a)

theorem kept :
    Under controller Z ∧ Under T Z ∧ Under S Z := by
  have k : Under (app T controller) Z :=
    (((((same (app T controller)).right S).left Orientation.ds).right S).right
      Orientation.ds).trans (bottom back (Orientation.bottom controller))
  have g : Under T Z := ((same _).left controller).trans k
  exact ⟨((same _).right T).trans k,g,((same S).left S).trans g⟩

end

#print axioms Fixed50.Sharing.Under.trans
#print axioms Fixed50.Sharing.Under.left
#print axioms Fixed50.Sharing.Under.right
#print axioms Fixed50.Sharing.Under.triple
#print axioms Fixed50.Sharing.inner
#print axioms Fixed50.Sharing.arg
#print axioms Fixed50.Sharing.carry
#print axioms Fixed50.Sharing.field
#print axioms Fixed50.Sharing.bottom
#print axioms Fixed50.Sharing.kept
end Fixed50.Sharing
