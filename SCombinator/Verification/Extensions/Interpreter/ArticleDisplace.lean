import ArticleCoords

/- A masked jump reads at departure, constrains only the open interval,
   and neither reads nor overwrites the bit at the arrival position. -/
namespace ArticleDisplace
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleMotion ArticlePhysical ArticleCoords
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
noncomputable section

def Window (f : Ray) (i : Nat) (d : Bool) : Nat → Nat → Prop
 | 0,_ => True
 | k+1,m => (m%2=1 → f (go i d 1)=false) ∧ Window f (go i d 1) d k (m/2)

def Look (f : Ray) (i : Nat) (d : Bool) (k : Nat) (l : Word) :=
  ∀ j, j < k → Tape.top (l.drop j) = f (go i d (j+1))

variable {f : Ray} {i k m : Nat} {b d : Bool} {q t : Fin 828} {c : C} {r : Word}
theorem earlierBit (j : Nat) (h : j<i) :
    Tape.top ((back f i ++ r).drop j) = f (i-(j+1)) := by
  induction i generalizing j with
  | zero => omega
  | succ i ih =>
    cases j with
    | zero => rw [back];rfl
    | succ j =>
      rw [back,List.cons_append,List.drop_succ_cons]
      rw [show i+1-(j+1+1) = i-(j+1) by omega]
      exact ih j (by omega)

theorem look (v : Fits f r q i c) (h : d=true → k ≤ i) :
    Look f i d k (ahead c d) := by
  intro j hj
  cases d
  · change Tape.top (c.left.drop j)=f (i+(j+1))
    rw [v.left]
    congr 1
    omega
  · change Tape.top (c.right.drop j)=f (i-(j+1))
    rw [v.right]
    exact earlierBit j (by have := h rfl;omega)

theorem mask {l : Word} (h : Look f i d k l) (v : Window f i d k m) :
    allowed k m l := by
  induction k generalizing i l m with
  | zero => exact trivial
  | succ k ih =>
    refine ⟨fun a => (h 0 (by omega)).trans (v.1 a),ih ?_ v.2⟩
    intro j lt
    rw [← List.drop_one,List.drop_drop,h (1+j) (by omega)]
    congr 1
    cases d <;> simp [go] <;> omega

theorem jump (v : Fits f r q i c) (legal : d=true → k+1 ≤ i)
    (test : ArticleTable.check ⟨q.val,(f i).toNat,b.toNat,d.toNat,k+1,2*m,t.val⟩=true)
    (zeros : Window f i d k m) :
    ∃ e, Walk c (k+1) e ∧ Fits (put f i b) r t (go i d (k+1)) e := by
  have a := mask (look v (d:=d) (k:=k) (fun h => by have := legal h;omega)) zeros
  rw [← v.state,← v.bit] at test
  refine ⟨_,checked c t b d k m test a,?_⟩
  have start := v.move t b (d:=d) (fun h => by have := legal h;omega)
  have f' := start.slideTo t (k:=k) (d:=d) (by
    intro h
    subst d
    have := legal rfl
    change k ≤ i-1
    omega)
  rw [show go (go i d 1) d k=go i d (k+1) by cases d <;> simp [go] <;> omega] at f'
  exact f'

theorem pass (v : Fits f r q i c) (legal : d=true → k+1 ≤ i)
    (test : ArticleTable.check ⟨q.val,(f i).toNat,(f i).toNat,d.toNat,k+1,2*m,t.val⟩=true)
    (zeros : Window f i d k m) :
    ∃ e, Walk c (k+1) e ∧ Fits f r t (go i d (k+1)) e := by
  simpa only [same] using jump v legal test zeros

end
end ArticleDisplace
#print axioms ArticleDisplace.mask
#print axioms ArticleDisplace.jump
#print axioms ArticleDisplace.pass
