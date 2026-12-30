import RotorTests
import StackProof
namespace OrderTrace
open Routes60
variable {Q A : Type}
structure Trace (Q A : Type) where
  q : Nat → Q
  top : Nat → A
  tail : Nat → List A
  rule : Q → A → Q × List A
  advance : ∀ i, (q (i+1),top (i+1)::tail (i+1)) =
    ((rule (q i) (top i)).1,(rule (q i) (top i)).2 ++ tail i)
  keys : List (Q × A)
  covers : ∀ i, (q i,top i) ∈ keys
  emit : Q → A → Option Nat
def floorAt (t : Trace Q A) (i : Nat) := ∀ n, (t.tail i).length ≤ (t.tail (i+n)).length
theorem minimum (f : Nat → Nat) (i : Nat) : ∃ j, i ≤ j ∧ ∀ n, f j ≤ f (j+n) := by
  by_cases e : ∀ n, f i ≤ f (i+n)
  · exact ⟨i,Nat.le_refl _,e⟩
  have g : ∃ n, f (i+n) < f i := Classical.byContradiction fun h =>
    e (fun n => Nat.le_of_not_gt fun a => h ⟨n,a⟩)
  obtain ⟨n,l⟩ := g
  obtain ⟨j,a,b⟩ := minimum f (i+n)
  exact ⟨j,by omega,b⟩
termination_by f i
theorem repeatHead (t : Trace Q A) {i j : Nat} (lo : floorAt t i)
    (e : (t.q i,t.top i) = (t.q j,t.top j)) (n : Nat) :
    t.q (i+n) = t.q (j+n) ∧ t.top (i+n) = t.top (j+n) ∧
    ∃ r, t.tail (i+n) = r ++ t.tail i ∧ t.tail (j+n) = r ++ t.tail j := by
  induction n with
  | zero => exact ⟨(Prod.mk.inj e).1,(Prod.mk.inj e).2,[],rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,b,r,h,k⟩ := ih
    obtain ⟨qi,si⟩ := Prod.mk.inj (t.advance (i+n))
    obtain ⟨qj,sj⟩ := Prod.mk.inj (t.advance (j+n))
    rw [a,b] at qi si
    rw [h,← List.append_assoc] at si
    rw [k,← List.append_assoc] at sj
    refine ⟨qi.trans qj.symm,?_⟩
    cases he : (t.rule (t.q (j+n)) (t.top (j+n))).2 ++ r with
    | nil =>
      rw [he] at si
      have x := congrArg List.length si
      simp only [List.length_cons,List.nil_append] at x
      have l := lo (n+1)
      rw [← Nat.add_assoc] at l
      omega
    | cons c cs =>
      rw [he] at si sj
      obtain ⟨x,y⟩ := List.cons.inj si
      obtain ⟨u,v⟩ := List.cons.inj sj
      exact ⟨x.trans u.symm,cs,y,v⟩
def out (t : Trace Q A) (i : Nat) := t.emit (t.q i) (t.top i)
def clock (t : Trace Q A) : Nat → Nat
 | 0 => 0
 | i+1 => clock t i + if (out t i).isSome then 1 else 0
theorem mono (t : Trace Q A) {i j : Nat} (h : i≤j) : clock t i ≤ clock t j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [clock]; omega
def Infinite (t : Trace Q A) := ∀ b, ∃ i, b < clock t i
theorem recur (t : Trace Q A) (live : Infinite t) :
    ∃ i j, clock t i < clock t j ∧ ∀ n, out t (i+n) = out t (j+n) := by
  apply Classical.byContradiction
  intro bad
  have bound (ks : List (Q × A)) : ∃ b, ∀ i, floorAt t i → (t.q i,t.top i) ∈ ks → clock t i ≤ b := by
    induction ks with
    | nil => exact ⟨0,by simp⟩
    | cons a ks ih =>
      obtain ⟨b,h⟩ := ih
      by_cases e : ∃ i, floorAt t i ∧ (t.q i,t.top i) = a
      · obtain ⟨i,f,r⟩ := e
        refine ⟨clock t i + b,?_⟩
        intro j fj hj
        rcases List.mem_cons.mp hj with k|k
        · have g : clock t j ≤ clock t i := by
            apply Nat.le_of_not_gt
            intro ll
            apply bad
            refine ⟨i,j,ll,fun n => ?_⟩
            obtain ⟨x,y,_⟩ := repeatHead t f (r.trans k.symm) n
            unfold out; rw [x,y]
          omega
        · have := h j fj k; omega
      · refine ⟨b,fun i f g => h i f ?_⟩
        exact (List.mem_cons.mp g).resolve_left (fun k => e ⟨i,f,k⟩)
  obtain ⟨b,h⟩ := bound t.keys
  obtain ⟨i,hi⟩ := live b
  obtain ⟨j,e,f⟩ := minimum (fun u => (t.tail u).length) i
  have := h j f (t.covers j)
  have := mono t e
  omega
theorem reach (t : Trace Q A) (live : Infinite t) (i k : Nat) :
    ∃ n, clock t (i+n) = clock t i+k ∧ (out t (i+n)).isSome := by
  obtain ⟨j,h⟩ := live (clock t i+k)
  have ex (j : Nat) (h : clock t i+k < clock t j) :
      ∃ s, i ≤ s ∧ clock t s = clock t i+k ∧ (out t s).isSome := by
    induction j with
    | zero => rw [clock] at h; omega
    | succ j ih =>
      by_cases a : clock t i+k < clock t j
      · exact ih a
      rw [clock] at h
      have b : i ≤ j := by
        apply Nat.le_of_not_gt; intro l
        have := mono t (show j+1 ≤ i from l)
        rw [clock] at this; omega
      split at h
      · exact ⟨j,b,by omega,by assumption⟩
      · omega
  obtain ⟨s,a,b⟩ := ex j h
  exact ⟨s-i,by rw [Nat.add_sub_of_le a]; exact b⟩
theorem periodic (t : Trace Q A) (live : Infinite t) (f : Nat → Nat)
    (read : ∀ i, (out t i).isSome → out t i = some (f (clock t i))) :
    ∃ b d, 0<d ∧ ∀ n, b≤n → f n = f (n+d) := by
  obtain ⟨i,j,h,e⟩ := recur t live
  let d := clock t j-clock t i
  have diff (n : Nat) : clock t (j+n) = clock t (i+n) + d := by
    induction n with
    | zero => simp only [Nat.add_zero]; unfold d; omega
    | succ n ih =>
      rw [← Nat.add_assoc,← Nat.add_assoc,clock,clock,ih,e n]; omega
  refine ⟨clock t i,d,by unfold d; omega,?_⟩
  intro m hm
  obtain ⟨n,k,r⟩ := reach t live i (m-clock t i)
  rw [Nat.add_sub_of_le hm] at k
  have g := e n
  have w := read (j+n) (by rw [← g];exact r)
  rw [read _ r,w,diff,k] at g
  exact Option.some.inj g

def a (i : Nat) : Bits := if i=0 then [true,true] else [false,true,false,true]
def start := Active.encode 2 a 0 [true,false]
def one := Active.step 2 a
def qv (n m : Nat) : Active.State :=
  (0,List.replicate n 1 ++ 0 :: List.replicate m 1)
def bit (n : Nat) := (Cursor.run one n start).2.headD 9
theorem advance0 (m : Nat) : one (qv 0 m) = qv m 1 := rfl
theorem advance1 (n m : Nat) : one (qv (n+1) m) = qv n (m+2) := by
  have e : Active.labels 2 a 0 (a 1) = [1,1] := rfl
  simp only [one,qv,List.replicate_succ,List.cons_append,Active.step,e,List.append_assoc]
  have b : List.replicate m (1:Nat) ++ [1,1] = List.replicate (m+2) 1 := by rw [List.replicate_succ',List.replicate_succ',List.append_assoc]; rfl
  rw [b]
  rfl
theorem front (k n m : Nat) :
    Cursor.run one k (qv (n+k) m) = qv n (m+2*k) := by
  induction k generalizing m with
  | zero => simp [Cursor.run]
  | succ k ih =>
    rw [← Nat.add_assoc,Active.tail,advance1,ih,show m+2+2*k=m+2*(k+1) by omega]
theorem cat (i j : Nat) (s : Active.State) :
    Cursor.run one (i+j) s = Cursor.run one j (Cursor.run one i s) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← Nat.add_assoc,Cursor.run,ih];rfl
theorem generation (k : Nat) :
    ∃ n m, k≤n ∧ k≤m ∧ Cursor.run one n start = qv 0 m := by
  induction k with
  | zero => exact ⟨0,0,by decide,by decide,rfl⟩
  | succ k ih =>
    obtain ⟨n,m,h,l,e⟩ := ih
    refine ⟨n+1+m,1+2*m,by omega,by omega,?_⟩
    rw [cat,Cursor.run,e,advance0]
    simpa using front m 0 1
theorem impossible (t : Trace Q A) (live : Infinite t) :
    ¬ ∀ i, (out t i).isSome → out t i = some (bit (clock t i)) := by
  intro read
  obtain ⟨b,d,pos,e⟩ := periodic t live bit read
  obtain ⟨n,m,x,y,h⟩ := generation (b+d)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d≠0 by omega)
  have g := e n (by omega)
  unfold bit at g
  rw [cat n, h,Active.tail,advance0] at g
  have z : Cursor.run one k (qv m 1) = qv (m-k) (1+2*k) := by
    simpa [Nat.sub_add_cancel (by omega : k ≤ m)] using front k (m-k) 1
  rw [z,show m-k=m-k-1+1 by omega] at g
  contradiction
#print axioms periodic
#print axioms impossible
end OrderTrace
