import ArticleSquare

/- A proof language for the positive work area. No step of this
   language is executable without a walk of the physical table. -/
namespace ArticleLane
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleCoords ArticleDisplace ArticleSquare
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
noncomputable section

def off : Ray := fun _ => false
def hot (i : Nat) : Ray := fun k => decide (k=i)
def grid (c h t u p j v : Ray) (i : Nat) : Bool :=
  let a := i/8
  match i%8 with
  | 0 => hot 0 a
  | 1 => c a
  | 2 => h a
  | 3 => t a
  | 4 => u a
  | 5 => p a
  | 6 => j a
  | _ => v a

variable (c h t u p j v : Ray)
@[simp] theorem lane0 (i : Nat) :
    grid c h t u p j v (8*i)=hot 0 i := by
  unfold grid
  rw [show (8*i)/8=i by omega,show (8*i)%8=0 by omega]
  rfl
@[simp] theorem lane1 (i : Nat) :
    grid c h t u p j v (8*i+1)=c i := by
  unfold grid
  rw [show (8*i+1)/8=i by omega,show (8*i+1)%8=1 by omega]
  rfl
@[simp] theorem lane2 (i : Nat) :
    grid c h t u p j v (8*i+2)=h i := by
  unfold grid
  rw [show (8*i+2)/8=i by omega,show (8*i+2)%8=2 by omega]
  rfl
@[simp] theorem lane3 (i : Nat) :
    grid c h t u p j v (8*i+3)=t i := by
  unfold grid
  rw [show (8*i+3)/8=i by omega,show (8*i+3)%8=3 by omega]
  rfl
@[simp] theorem lane4 (i : Nat) :
    grid c h t u p j v (8*i+4)=u i := by
  unfold grid
  rw [show (8*i+4)/8=i by omega,show (8*i+4)%8=4 by omega]
  rfl
@[simp] theorem lane5 (i : Nat) :
    grid c h t u p j v (8*i+5)=p i := by
  unfold grid
  rw [show (8*i+5)/8=i by omega,show (8*i+5)%8=5 by omega]
  rfl
@[simp] theorem lane6 (i : Nat) :
    grid c h t u p j v (8*i+6)=j i := by
  unfold grid
  rw [show (8*i+6)/8=i by omega,show (8*i+6)%8=6 by omega]
  rfl
@[simp] theorem lane7 (i : Nat) :
    grid c h t u p j v (8*i+7)=v i := by
  unfold grid
  rw [show (8*i+7)/8=i by omega,show (8*i+7)%8=7 by omega]
  rfl
abbrev Label := Fin 828
def Trip (f : Ray) (q : Label) (i : Nat) (g : Ray) (s : Label) (x : Nat) :=
  ∀ r y, Fits f r q i y → ∃ k z, Walk y k z ∧ Fits g r s x z

variable {f g a : Ray} {i k m x y : Nat} {b d : Bool} {q s w : Label}
theorem Trip.refl (f : Ray) (q : Label) (i : Nat) : Trip f q i f q i :=
  fun _ _ h => ⟨_,_,.done _,h⟩
theorem Trip.trans (h1 : Trip f q i g s x) (h2 : Trip g s x a w y) :
    Trip f q i a w y := by
  intro r z h
  obtain ⟨_,_,u1,v1⟩ := h1 _ _ h
  obtain ⟨_,_,u2,v2⟩ := h2 _ _ v1
  exact ⟨_,_,concat u1 u2,v2⟩

theorem jumpTo (dir : d=true → k+1 ≤ i) (dst : go i d (k+1)=x)
    (test : ArticleTable.check ⟨q.val,(f i).toNat,b.toNat,d.toNat,k+1,2*m,s.val⟩=true)
    (zeros : Window f i d k m) (write : put f i b = g) : Trip f q i g s x := by
  intro r z h
  obtain ⟨a,u,v⟩ := ArticleDisplace.jump h dir test zeros
  rw [write,dst] at v
  exact ⟨_,a,u,v⟩

theorem sameTo (dir : d=true → k+1 ≤ i) (dst : go i d (k+1)=x)
    (test : ArticleTable.check ⟨q.val,(f i).toNat,(f i).toNat,d.toNat,k+1,2*m,s.val⟩=true)
    (zeros : Window f i d k m) : Trip f q i f s x :=
  jumpTo dir dst test zeros (same _ _)

theorem upwards (f : Ray) (q : Label) (x n : Nat)
    (step : ∀ i, i<n → Trip f q (8*i+x) f q (8*(i+1)+x)) :
    Trip f q x f q (8*n+x) := by
  induction n with
  | zero => simpa only [Nat.mul_zero,Nat.zero_add] using Trip.refl f q x
  | succ n ih => exact (ih (fun i h => step i (by omega))).trans (step n (by omega))

theorem downwards (f : Ray) (q : Label) (n : Nat)
    (step : ∀ i, Trip f q (8*(i+1)) f q (8*i)) :
    Trip f q (8*n) f q 0 := by
  induction n with
  | zero => exact Trip.refl _ _ _
  | succ n ih => exact (step n).trans ih

@[simp] theorem hit (i : Nat) : hot i i=true := by simp [hot]
theorem miss {i j : Nat} (e : i<j) : hot j i=false := by simp [hot,ne_of_lt e]
theorem behind (i : Nat) : hot 0 (i+1)=false := by simp [hot]

theorem setHot (i : Nat) : put off i true = hot i := by
  funext k
  by_cases h : k=i <;> simp [h,off,hot,put]
theorem clearHot (i : Nat) : put (hot i) i false = off := by
  funext k
  by_cases h : k=i <;> simp [h,off,hot,put]
theorem punch1 (i : Nat) (b : Bool) :
    put (grid c h t u p j v) (8*i+1) b =
      grid (put c i b) h t u p j v := by
  funext z
  have eq : z=8*i+1 ↔ z%8=1 ∧ z/8=i := by omega
  unfold put grid
  simp only [eq]
  have r : z%8=0 ∨ z%8=1 ∨ z%8=2 ∨ z%8=3 ∨ z%8=4 ∨ z%8=5 ∨ z%8=6 ∨ z%8=7 := by omega
  rcases r with r|r|r|r|r|r|r|r <;> simp [r]
theorem punch2 (i : Nat) (b : Bool) :
    put (grid c h t u p j v) (8*i+2) b =
      grid c (put h i b) t u p j v := by
  funext z
  have eq : z=8*i+2 ↔ z%8=2 ∧ z/8=i := by omega
  unfold put grid
  simp only [eq]
  have r : z%8=0 ∨ z%8=1 ∨ z%8=2 ∨ z%8=3 ∨ z%8=4 ∨ z%8=5 ∨ z%8=6 ∨ z%8=7 := by omega
  rcases r with r|r|r|r|r|r|r|r <;> simp [r]
theorem punch3 (i : Nat) (b : Bool) :
    put (grid c h t u p j v) (8*i+3) b =
      grid c h (put t i b) u p j v := by
  funext z
  have eq : z=8*i+3 ↔ z%8=3 ∧ z/8=i := by omega
  unfold put grid
  simp only [eq]
  have r : z%8=0 ∨ z%8=1 ∨ z%8=2 ∨ z%8=3 ∨ z%8=4 ∨ z%8=5 ∨ z%8=6 ∨ z%8=7 := by omega
  rcases r with r|r|r|r|r|r|r|r <;> simp [r]
theorem punch4 (i : Nat) (b : Bool) :
    put (grid c h t u p j v) (8*i+4) b =
      grid c h t (put u i b) p j v := by
  funext z
  have eq : z=8*i+4 ↔ z%8=4 ∧ z/8=i := by omega
  unfold put grid
  simp only [eq]
  have r : z%8=0 ∨ z%8=1 ∨ z%8=2 ∨ z%8=3 ∨ z%8=4 ∨ z%8=5 ∨ z%8=6 ∨ z%8=7 := by omega
  rcases r with r|r|r|r|r|r|r|r <;> simp [r]
theorem punch6 (i : Nat) (b : Bool) :
    put (grid c h t u p j v) (8*i+6) b =
      grid c h t u p (put j i b) v := by
  funext z
  have eq : z=8*i+6 ↔ z%8=6 ∧ z/8=i := by omega
  unfold put grid
  simp only [eq]
  have r : z%8=0 ∨ z%8=1 ∨ z%8=2 ∨ z%8=3 ∨ z%8=4 ∨ z%8=5 ∨ z%8=6 ∨ z%8=7 := by omega
  rcases r with r|r|r|r|r|r|r|r <;> simp [r]
theorem punch7 (i : Nat) (b : Bool) :
    put (grid c h t u p j v) (8*i+7) b =
      grid c h t u p j (put v i b) := by
  funext z
  have eq : z=8*i+7 ↔ z%8=7 ∧ z/8=i := by omega
  unfold put grid
  simp only [eq]
  have r : z%8=0 ∨ z%8=1 ∨ z%8=2 ∨ z%8=3 ∨ z%8=4 ∨ z%8=5 ∨ z%8=6 ∨ z%8=7 := by omega
  rcases r with r|r|r|r|r|r|r|r <;> simp [r]

end
end ArticleLane
#print axioms ArticleLane.jumpTo
#print axioms ArticleLane.sameTo
#print axioms ArticleLane.punch1
#print axioms ArticleLane.punch7
