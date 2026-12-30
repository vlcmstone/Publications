import Cycle
namespace Anchor
open Head45 Head45.Term Return47 Routes60 Dir Cycle
structure State where
  mode : Dir
  l : Wd
  r : Wd
inductive Step : State → State → Prop
 | left (i w l r) : Step ⟨A,op i w :: l,r⟩ ⟨i,w++l,w++r⟩
 | right (i w l r) : Step ⟨B,l,op i w :: r⟩ ⟨i,w++l,w++r⟩
 | keep (i w l r) : Step ⟨C,l,op i w :: r⟩ ⟨i,w++l,w++op i w :: r⟩
def Active (u p q : Term) (a : State) := At u p q a.mode a.l a.r
theorem sound {u p q : Term} {a b : State} (h : Step a b)
    (v : Active u p q a) : Active u p q b := by
  cases h with
  | left i w l r => exact Routes60.left (w:=w) (i:=i) v
  | right i w l r => exact rightStep (w:=w) (i:=i) v
  | keep i w l r => exact retain (w:=w) (i:=i) v
def count (k : Nat) : Wd → Nat
 | [] => 0
 | x::r => (if k ≤ size x then 1 else 0) + count k r
def total (k : Nat) (a : State) := count k a.l + count k a.r
theorem erase (k : Nat) (w r : Wd) (u : Term) (h : size (make w u) ≤ k) :
    count k (w++r) = count k r := by
  induction w generalizing u with
  | nil => rfl
  | cons g w ih =>
    change size (make w (install u (row g))) ≤ k at h
    have e := Nat.le_trans (grow w _) h
    have lt : size g < k := by simp only [install,row,delta,size] at e; omega
    rw [List.cons_append,count,ite_eq_right (Nat.not_le_of_lt lt),Nat.zero_add,ih _ h]
def rank (a : State) := size ((match a.mode with | A => a.l | _ => a.r).headD S)
theorem drop {k : Nat} {a b : State} (s : Step a b) (h : rank a ≤ k) :
    total k b ≤ total k a ∧ count k b.r ≤ count k a.r ∧
    (total k b = total k a → count k a.r = 0 → rank a < k) := by
  cases s <;> rename_i i w l r <;>
    change size (op i w) ≤ k at h
  all_goals
    simp only [total,erase k w _ (cmd i) h,count]
    change _ ∧ _ ∧ (_ → _ → size (op i w) < k)
    split <;> omega
def mass : Wd → Nat
 | [] => 0
 | x::r => size x + mass r
theorem empty (k : Nat) (r : Wd) (h : mass r < k) : count k r = 0 := by
  induction r with
  | nil => rfl
  | cons x r ih =>
    rw [mass] at h
    rw [count,ite_eq_right (by omega),ih (by omega)]
theorem top {k : Nat} {a b : State} (s : Step a b) (h : total k a = 0) : rank a < k := by
  cases s <;> rename_i i w l r <;>
    change size (op i w) < k <;> simp only [total,count] at h <;> split at h <;> omega
theorem flat (f : Nat → Nat) (s : ∀ i, f (i+1) ≤ f i) :
    ∃ n, ∀ i, n ≤ i → f i = f n := by
  have descend (a b : Nat) (h : a ≤ b) : f b ≤ f a := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    induction j with
    | zero => exact Nat.le_refl _
    | succ i ih => exact Nat.le_trans (s (a+i)) (ih (by omega))
  suffices ∀ v n, f n = v → ∃ m, ∀ i, m ≤ i → f i = f m from this _ 0 rfl
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro n e
    by_cases h : ∃ i, n ≤ i ∧ f i < v
    · obtain ⟨i,_,l⟩ := h
      exact ih _ l i rfl
    refine ⟨n,fun i l => Nat.le_antisymm (descend n i l) ?_⟩
    exact Nat.le_of_not_gt (fun z => h ⟨i,l,by omega⟩)
theorem hold {k : Nat} {a b : State} (s : Step a b)
    (h : rank a = k) (e : total k b = total k a) :
    a.mode = C ∧ ∃ x l, a.r = x::l ∧ size x = k := by
  cases s <;> rename_i i w l r <;> change size (op i w) = k at h
  all_goals
    simp only [total,erase k w _ (cmd i) (Nat.le_of_eq h),count,h,Nat.le_refl,↓reduceIte] at e
  · omega
  · omega
  · exact ⟨rfl,_,_,rfl,h⟩
theorem preserve {k : Nat} {a b : State} (s : Step a b)
    (h : rank a ≤ k) (e : total k b = total k a)
    {x : Term} {l : Wd} (sx : size x = k)
    (r : ∃ w, a.r = w ++ x::l) : ∃ w, b.r = w ++ x::l := by
  obtain ⟨w,r⟩ := r
  cases s with
  | left i v m n => exact ⟨v++w,by simp [show n = w ++ x::l from r]⟩
  | keep i v m n => exact ⟨v++w,by simp [show op i v::n = w ++ x::l from r]⟩
  | right i v m n =>
    change op i v::n = w ++ x::l at r
    cases w with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at r
      have j := hold (Step.right i v m n) (k:=k) (r.1 ▸ sx) e
      cases j.1
    | cons g w =>
      simp only [List.cons_append,List.cons.injEq] at r
      exact ⟨v++w,by simp [r.2]⟩
theorem add (k : Nat) (w r : Wd) : count k (w++r) = count k w + count k r := by
  induction w with
  | nil => simp [count]
  | cons x w ih => simp only [List.cons_append,count,ih,Nat.add_assoc]
def Returns (f : Nat → State) :=
  ∃ x l t, (∀ n, t ≤ n → ∃ w, (f n).r = w ++ x::l) ∧
    ∀ n, ∃ j, n ≤ j ∧ (f j).mode = C ∧ (f j).r = x::l
theorem recur (k : Nat) (f : Nat → State) (s : ∀ i, Step (f i) (f (i+1)))
    (h : ∀ i, rank (f i) ≤ k) : Returns f := by
  induction k generalizing f with
  | zero =>
    have u := h 0
    unfold rank at u
    generalize (match (f 0).mode with | A => (f 0).l | _ => (f 0).r).headD S = g at u
    cases g <;> simp [size] at u
  | succ k ih =>
    by_cases often : ∀ n, ∃ i, n ≤ i ∧ rank (f i) = k+1
    · obtain ⟨b,v⟩ := flat (fun i => total (k+1) (f i)) (fun i => (drop (s i) (h i)).1)
      obtain ⟨c,u⟩ := flat (fun i => count (k+1) (f i).r) (fun i => (drop (s i) (h i)).2.1)
      have eq (i : Nat) (l : b ≤ i) : total (k+1) (f (i+1)) = total (k+1) (f i) :=
        (v (i+1) (by omega)).trans (v i l).symm
      obtain ⟨t,ht,rt⟩ := often (b+c)
      obtain ⟨_,x,l,r,sx⟩ := hold (s t) rt (eq t (by omega))
      have per (n : Nat) (le : t ≤ n) : ∃ w, (f n).r = w ++ x::l := by
        obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
        clear le
        induction d with
        | zero => exact ⟨[],r⟩
        | succ d hd => exact preserve (s (t+d)) (h _) (eq _ (by omega)) sx hd
      refine ⟨x,l,t,per,?_⟩
      intro n
      obtain ⟨j,hj,rj⟩ := often (n+t)
      obtain ⟨m,y,z,a,sy⟩ := hold (s j) rj (eq j (by omega))
      obtain ⟨w,d⟩ := per j (by omega)
      have q : count (k+1) (f j).r = count (k+1) (f t).r :=
        (u j (by omega)).trans (u t (by omega)).symm
      rw [d,r,add] at q
      refine ⟨j,by omega,m,?_⟩
      cases w with
      | nil => exact d
      | cons g w =>
        rw [a,List.cons_append,List.cons.injEq] at d
        rw [← d.1,count,sy,ite_eq_left (Nat.le_refl _)] at q
        omega
    · have ex : ∃ n, ∀ i, n ≤ i → rank (f i) ≤ k := by
        apply Classical.byContradiction
        intro bad
        apply often
        intro n
        apply Classical.byContradiction
        intro no
        apply bad
        refine ⟨n,fun i l => ?_⟩
        have := h i
        exact Nat.le_of_not_gt (fun z => no ⟨i,l,by omega⟩)
      obtain ⟨n,e⟩ := ex
      obtain ⟨x,l,t,p,q⟩ := ih (fun i => f (n+i)) (fun i => s (n+i)) (fun i => e _ (by omega))
      refine ⟨x,l,n+t,?_,?_⟩
      · intro i hi
        obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ i by omega)
        exact p j (by omega)
      · intro i
        obtain ⟨j,a,g,d⟩ := q i
        exact ⟨n+j,by omega,g,d⟩
theorem anchor (f : Nat → State) (s : ∀ i, Step (f i) (f (i+1))) : Returns f := by
  let k := mass (f 0).l + mass (f 0).r + 1
  have inv (n : Nat) : total k (f n) = 0 := by
    induction n with
    | zero =>
      unfold total
      rw [empty k _ (by unfold k; omega),empty k _ (by unfold k; omega)]
    | succ i ih =>
      have e := (drop (s i) (Nat.le_of_lt (top (s i) ih))).1
      omega
  exact recur k f s (fun i => Nat.le_of_lt (top (s i) (inv i)))
theorem noEmpty (f : Nat → State) (s : ∀ i, Step (f i) (f (i+1)))
    (e : ∀ n, ∃ i, n ≤ i ∧ (f i).r = []) : False := by
  obtain ⟨x,l,t,p,_⟩ := anchor f s
  obtain ⟨i,h,d⟩ := e t
  obtain ⟨w,j⟩ := p i h
  rw [d] at j
  cases w <;> cases j
#print axioms sound
#print axioms anchor
#print axioms noEmpty
end Anchor
namespace Printer
open Head45 Head45.Term Return47 Routes60 Dir Indexed
def writer (k : Nat) := op B [loan k,g0]
def block (k : Nat) := ls k ++ [loan k,g0]
def tape (k : Nat) : Nat → Wd
 | 0 => []
 | n+1 => block k ++ tape k n
def seed (k : Nat) := peek ⬝ plain S (cell (writer k) S)
def Ready (k n : Nat) (x : Term) :=
  Left S (tape k n) x ∧ Right S [writer k] x
theorem turn {x : Term} {k n : Nat} (a : Ready k n x) :
    ∃ z i, 3 ≤ i ∧ Pre i (x ⬝ e x) z (e z) ∧ Ready k (n+1) z := by
  obtain ⟨b,y,h,f⟩ := a
  let m := view y (e x)
  have v : Via m x := ⟨fun _ => ⟨15,fun _ => ⟨_,rfl⟩⟩,
    fun _ => ⟨13,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩⟩
  have p := act (i:=B) (w:=[loan k,g0]) (u:=writer k ⬝ m)
    (show Go (writer k ⬝ m) (writer k) m from ⟨0,fun _ => ⟨_,rfl⟩⟩)
    (passL (show Next m x from fun _ => ⟨6,fun _ => ⟨_,rfl⟩⟩) b)
    (passR v (show Right S [writer k] x from ⟨y,h,f⟩))
  obtain ⟨z,⟨j,g⟩,l,r⟩ := rg (loanB k p)
  obtain ⟨i,u⟩ := h.re x
  have c : Pre 3 (cell (writer k) y ⬝ e x) (writer k) m := fun _ => ⟨_,rfl⟩
  refine ⟨z,i+3+j,by omega,Preserve.timed (Preserve.timed u c) g,?_,r⟩
  unfold tape block
  rw [List.append_assoc]
  exact l
theorem forever (k n : Nat) :
    ∃ z i, 22+3*n ≤ i ∧ Pre i (seed k) z (e z) ∧ Ready k n z := by
  induction n with
  | zero =>
    exact ⟨plain S (cell (writer k) S),22,by decide,fun _ => ⟨_,rfl⟩,
      plainT _ _,S,plainVia _ _,ident _⟩
  | succ n ih =>
    obtain ⟨x,i,h,u,a⟩ := ih
    obtain ⟨z,j,b,v,r⟩ := turn a
    exact ⟨z,i+j,by omega,Preserve.timed u v,r⟩
theorem length (k n : Nat) : (tape k n).length = (k+2)*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tape,List.length_append,ih,Nat.mul_succ,Nat.add_comm]
    simp [block,ls]
theorem closed (k : Nat) : Indexed.pure (seed k) = true := by
  have b (j : Nat) (x : Term) (h : Indexed.pure x = true) :
      Indexed.pure (make (ls j) x) = true := by
    induction j generalizing x with
    | zero => exact h
    | succ j ih =>
      apply ih (install x (row b0))
      simp only [row,install,Indexed.pure,h]
      decide
  have q : Indexed.pure (loan k) = true := b k pop (by decide)
  simp only [seed,plain,cell,writer,op,make,row,install,delta,t,Indexed.pure,q]
  decide
#print axioms forever
#print axioms closed
#print axioms length
end Printer
