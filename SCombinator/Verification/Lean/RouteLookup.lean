import RouteCPU
namespace RouteCPU
open RouteSerial
set_option maxHeartbeats 3200000
def zeros : Bits → Nat
 | [] => 0
 | false::u => zeros u+1
 | true::u => zeros u
theorem zeroLen (q : Bits) : zeros q ≤ q.length := by
  induction q with
  | nil => exact Nat.le_refl _
  | cons a q ih => cases a <;> simp only [zeros,List.length_cons] <;> omega
theorem allZero (q : Bits) (v : value q=0) : zeros q = q.length := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    cases a
    · simp [value] at v
      rw [zeros,ih (by omega),List.length_cons]
    · simp [value] at v

variable (x y r l q z o : Bits)
theorem undo :
  Steps ⟨11,x,y,r,l,q,z,o⟩ (z.length+1)
    ⟨15,x,y,r,l,List.replicate z.length true ++ q,[],o⟩ := by
  induction z generalizing q with
  | nil => exact .go rfl (.nil _)
  | cons b z ih =>
    rw [List.length_cons,List.replicate_succ',List.append_assoc]
    exact .go rfl (ih (true::q))
theorem flush :
  Steps ⟨13,x,y,r,l,q,z,o⟩ (z.length+1) ⟨25,x,y,r,l,q,[],o⟩ := by
  induction z with
  | nil => exact .go rfl (.nil _)
  | cons b z ih => exact .go rfl ih

/-- Each borrowed zero pays twice, once on the way out and once on return. -/
theorem borrow :
   (value q = 0 ∧ Steps ⟨7,x,y,r,l,q,z,o⟩ (2*q.length+z.length+2) ⟨25,x,y,r,l,[],[],o⟩) ∨
   (∃ v i, value q = value v+1 ∧ v.length = q.length ∧
     i+2*zeros v = 2*zeros q+z.length+5 ∧
     Steps ⟨7,x,y,r,l,q,z,o⟩ i ⟨15,x,y,r,l,List.replicate z.length true ++ v,[],o⟩) := by
  induction q generalizing z with
  | nil =>
    left; refine ⟨rfl,?_⟩
    rw [List.length_nil,Nat.mul_zero,Nat.zero_add]
    exact .go rfl (flush _ _ _ _ _ _ _)
  | cons a q ih =>
    cases a with
    | true =>
      right
      exact ⟨false::q,z.length+3,by simp [value,Nat.add_comm],rfl,by rw [zeros,zeros]; omega,
        .go rfl (.go rfl (undo _ _ _ _ _ _ _))⟩
    | false =>
      rcases ih (true::z) with ⟨v,e⟩|⟨w,i,h,u,c,e⟩
      · left; refine ⟨by simp [value,v],?_⟩
        rw [List.length_cons] at e
        rw [List.length_cons,show 2*(q.length+1)+z.length+2=2*q.length+(z.length+1)+2+1 by omega]
        exact .go rfl e
      · right
        refine ⟨true::w,i+1,by simp [value]; omega,by simp [u],?_,?_⟩
        · rw [List.length_cons] at c
          rw [zeros,zeros]; omega
        · rw [List.length_cons,List.replicate_succ',List.append_assoc] at e
          exact .go rfl e

variable {n : Nat}
def seekTime (p : Fin n) (pre : List (Entry n)) (q : Bits) :=
  (pre.flatMap (encode p)).length + 5*pre.length + 2*zeros q + 2
theorem seek (p : Fin n) (pre : List (Entry n)) (h : value q = pre.length) :
  let w := pre.flatMap (encode p)
  Steps ⟨7,w++x,y,r,l,q,[],o⟩ (seekTime p pre q) ⟨25,x,w.reverse++y,r,l,[],[],o⟩ := by
  induction pre generalizing q y with
  | nil =>
    have e := (borrow x y r l q [] o).resolve_right (by
      rintro ⟨v,i,t,_⟩
      rw [List.length_nil] at h; omega)
    simp only [seekTime,List.flatMap_nil,List.length_nil,Nat.mul_zero,Nat.zero_add,
      allZero _ e.1,List.nil_append,List.reverse_nil]
    simpa using e.2
  | cons a s ih =>
    rw [List.length_cons] at h
    let u := s.flatMap (encode p)
    let w := encode p a
    have e := borrow (w++(u++x)) y r l q [] o
    obtain ⟨v,i,t,_,cost,f⟩ := e.resolve_left (by rintro ⟨g,_⟩; omega)
    have j := skip (u++x) y r l v [] o p a
    have b := ih (w.reverse++y) v (by omega)
    have all := (f.cat j).cat b
    change Steps ⟨7,(w++u)++x,y,r,l,q,[],o⟩ (seekTime p (a::s) q)
      ⟨25,x,(w++u).reverse++y,r,l,[],[],o⟩
    rw [List.append_assoc,List.reverse_append,List.append_assoc]
    rw [show seekTime p (a::s) q = i+(encode p a).length+seekTime p s v by
      simp only [seekTime,List.flatMap_cons,List.length_append,List.length_cons]
      rw [List.length_nil] at cost; omega]
    exact all

theorem seekBound (p : Fin n) (pre : List (Entry n)) (bound : q.length ≤ (width n)+1)
    (len : pre.length ≤ 2*n) (web : (pre.flatMap (encode p)).length ≤ x.length) :
    seekTime p pre q ≤ x.length+10*n+2*width n+4 := by
  have := zeroLen q
  unfold seekTime; omega
#print axioms borrow
#print axioms seek
#print axioms seekBound
end RouteCPU
