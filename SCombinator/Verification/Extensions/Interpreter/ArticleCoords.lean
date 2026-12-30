import ArticleMotion

/- Displacements at nonnegative positions. A physical column is eight
   consecutive positions. The left tail is tested by its answers on
   every index. To the right the entire finite word is kept literally. -/
namespace ArticleCoords
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleMotion ArticlePhysical
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
noncomputable section

abbrev Ray := Nat → Bool
def back (f : Ray) : Nat → Word
 | 0 => []
 | i+1 => f i :: back f i

structure Fits (f : Ray) (r : Word) (q : Fin 828) (i : Nat) (c : C) : Prop where
 state : c.q=q
 bit : c.a=f i
 left : ∀ j, Tape.top (c.left.drop j)=f (i+1+j)
 right : c.right=back f i ++ r

def put (f : Ray) (i : Nat) (b : Bool) : Ray :=
  fun j => if j=i then b else f j
def go (i : Nat) (d : Bool) (k : Nat) := if d then i-k else i+k

variable {f g : Ray} {i k m : Nat} {b d : Bool} {q t : Fin 828} {c : C} {r : Word}
theorem earlier (h : k ≤ i) : back (put f i b) k=back f k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [back,back,ih (by omega)]
    simp [put,show k≠i by omega]

theorem same (f : Ray) (i : Nat) : put f i (f i)=f := by
  funext j
  by_cases z : j=i <;> simp [put,z]

theorem Fits.out (u : Fits f r q i c) (t : Fin 828) (b : Bool) :
    Fits (put f i b) r t (i+1) (Tape.move c t b false) := by
  refine ⟨rfl,?_,?_,?_⟩
  · change Tape.top c.left=_
    simpa [put] using u.left 0
  · intro j
    change Tape.top (c.left.tail.drop j)=_
    rw [← List.drop_one,List.drop_drop,u.left]
    rw [put,ite_eq_right (by omega)]
    congr 1;omega
  · change b::c.right=_
    rw [u.right,back,earlier le_rfl]
    simp [put]

theorem Fits.inward (u : Fits f r q (i+1) c) (t : Fin 828) (b : Bool) :
    Fits (put f (i+1) b) r t i (Tape.move c t b true) := by
  refine ⟨rfl,?_,?_,?_⟩
  · change Tape.top c.right=_
    rw [u.right,back]
    simp [put,Tape.top]
  · intro j
    change Tape.top ((b::c.left).drop j)=_
    cases j with
    | zero => simp [Tape.top,put]
    | succ j =>
      rw [List.drop_succ_cons,u.left]
      rw [put,ite_eq_right (by omega)]
      congr 1;omega
  · change c.right.tail=_
    rw [u.right,back,earlier (by omega : i ≤ i+1)]
    rfl

theorem Fits.move (u : Fits f r q i c) (t : Fin 828) (b : Bool)
    (legal : d=true → 1 ≤ i) :
    Fits (put f i b) r t (go i d 1) (Tape.move c t b d) := by
  cases d
  · exact u.out t b
  · cases i with
    | zero => have := legal rfl;omega
    | succ i => exact u.inward t b

theorem Fits.slideTo (u : Fits f r q i c) (t : Fin 828) (legal : d=true → k ≤ i) :
    Fits f r t (go i d k) (slide t d k c) := by
  induction k generalizing q i c with
  | zero =>
    rw [show go i d 0=i by cases d <;> simp [go]]
    exact ⟨rfl,u.bit,u.left,u.right⟩
  | succ k ih =>
    have v := u.move t c.a (d:=d) (fun h => by have := legal h;omega)
    rw [u.bit,same,← u.bit] at v
    rw [slide,show go i d (k+1)=go (go i d 1) d k by cases d <;> simp [go] <;> omega]
    exact ih v (by intro h;subst d;have := legal rfl;change k ≤ i-1;omega)

end
end ArticleCoords
#print axioms ArticleCoords.Fits.move
#print axioms ArticleCoords.Fits.slideTo
