import ArticleLane
import ArticleProjection

namespace ArticleBits
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleCoords ArticleDisplace ArticleSquare ArticleLane
open ArticleProducer ArticleDispatchEntry
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
noncomputable section

variable {n : Nat} {p : Ray} {i : Nat} {b : Bool} {v w : Word}

/-- A finite interval of the P track. No condition on the next column. -/
def Has (p : Ray) (i : Nat) (w : Word) : Prop :=
  ∀ k, k<w.length → p (i+k)=ArticleSquare.bit w k

theorem Has.head (h : Has p i (b::v)) : p i=b := h 0 (by simp)

theorem Has.rest (h : Has p i (b::v)) : Has p (i+1) v := by
  intro k hk
  rw [Nat.add_assoc,Nat.add_comm 1,h _ (by simp [hk])]
  rfl

theorem Has.split (h : Has p i (v++w)) : Has p i v ∧ Has p (i+v.length) w := by
  constructor
  · intro j hj
    rw [h _ (by simp;omega),ArticleSquare.bit,ArticleSquare.bit,List.drop_append_of_le_length (Nat.le_of_lt hj)]
    cases e : v.drop j with
    | nil => have := congrArg List.length e; simp at this;omega
    | cons => rfl
  · intro j hj
    rw [Nat.add_assoc,h _ (by simp [hj]),ArticleSquare.bit,ArticleSquare.bit,← List.drop_drop,List.drop_left]

theorem segment (w : Word) : Has (ArticleSquare.bit w) 0 w := by
  intro k _
  rw [Nat.zero_add]

theorem after (a b : Word) : Has (ArticleSquare.bit (a++b)) a.length b := by
  simpa only [Nat.zero_add] using (Has.split (v:=a) (w:=b) (segment (a++b))).2

theorem empty (v : Word) : ArticleSquare.bit v v.length=false := by simp [ArticleSquare.bit,Tape.top]

theorem hasBit (v : Word) (b : Bool) (t : Word) : ArticleSquare.bit (v++b::t) v.length=b := by
  exact (after _ _).head

theorem lamp (i : Nat) : ArticleSquare.bit (light i)=hot i := by
  funext k
  induction i generalizing k with
  | zero => cases k <;> simp [ArticleSquare.bit,light,ArticleCounter.z,hot,Tape.top]
  | succ i ih =>
    rw [ArticleProjection.lightSucc]
    cases k with
    | zero => simp [ArticleSquare.bit,Tape.top,hot]
    | succ k =>
      change ArticleSquare.bit (light i) k=_
      rw [ih]
      simp [hot]

theorem view (P : Program n) (s : State n) :
    image P s = grid (hot (address P s.q).length) (hot s.left.length)
      (ArticleSquare.bit (data s)) off (ArticleSquare.bit (code P)) (resident s.log) (ArticleSquare.bit s.log) := by
  funext k
  have g : k%8=0 ∨ k%8=1 ∨ k%8=2 ∨ k%8=3 ∨ k%8=4 ∨ k%8=5 ∨ k%8=6 ∨ k%8=7 := by omega
  by_cases z : k=0
  · subst k; rfl
  unfold image board fields grid
  rcases g with g|g|g|g|g|g|g|g
  · simp [g,z,hot,show k/8≠0 by omega]
  all_goals simp only [g,z,ite_false,lamp]
  rfl

theorem setFirst (b d : Bool) (u : Word) : put (ArticleSquare.bit (b::u)) 0 d=ArticleSquare.bit (d::u) := by
  funext k
  cases k <;> rfl

theorem setTail (b d : Bool) (u : Word) (k : Nat) :
    put (ArticleSquare.bit (b::u)) (k+1) d = fun j => match j with
      | 0 => b
      | l+1 => put (ArticleSquare.bit u) k d l := by
  funext l
  cases l with
  | zero => simp [put,ArticleSquare.bit,Tape.top]
  | succ l => simp [put,ArticleSquare.bit]

theorem assign (l r : Word) (b d : Bool) :
    put (ArticleSquare.bit (l++b::r)) l.length d=ArticleSquare.bit (l++d::r) := by
  induction l with
  | nil => exact setFirst _ _ _
  | cons a l ih =>
    rw [List.cons_append,List.cons_append,List.length_cons,setTail,ih]
    funext j
    cases j <;> rfl

theorem writeData (s : State n) (a : Action n) :
    put (ArticleSquare.bit (data s)) s.left.length a.write = ArticleSquare.bit (data (ArticleProducer.takeStep s a)) := by
  have u := assign s.left.reverse s.right s.a a.write
  rw [List.length_reverse] at u
  change put (ArticleSquare.bit (s.left.reverse ++ s.a::s.right)) _ _ = _
  rw [u]
  cases s with
  | mk q b l r w =>
    cases a with
    | mk x dir out dest =>
      cases dir
      · cases l <;> simp [ArticleProducer.takeStep,data]
      · cases r with
        | cons => simp [ArticleProducer.takeStep,data,Tape.top]
        | nil =>
          simp only [ArticleProducer.takeStep,ite_true,data,List.reverse_cons,Tape.top,List.tail_nil,
            List.append_assoc,List.singleton_append]
          have tail (v : Word) : ArticleSquare.bit (v++[false])=ArticleSquare.bit v := by
            induction v with
            | nil => funext k;cases k <;> simp [ArticleSquare.bit,Tape.top]
            | cons b v ih =>
              funext k
              cases k with
              | zero => rfl
              | succ k => exact congrFun ih k
          simpa using (tail (l.reverse++[x])).symm

end
end ArticleBits
#print axioms ArticleBits.Has.split
#print axioms ArticleBits.view
#print axioms ArticleBits.writeData
