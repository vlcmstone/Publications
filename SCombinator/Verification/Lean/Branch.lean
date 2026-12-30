import Context
namespace Branch
open Head45 Head45.Term Return47 Routes60 Dir Indexed Reflection Multi
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
def ask : Bool → Wd | true => [g0,b0] | false => [b0]
def slot (k : Nat) : Bool → Wd
 | true => [a0]
 | false => loan k :: (Indexed.os k ++ [a0])
def L (w : Bits) := w.flatMap ask
def R (k : Nat) (z : Bits) := z.flatMap (slot k)
def rails : Bits → Bits
 | [] => []
 | b::w => b :: (!b) :: rails w
def data (w : Bits) := rails (Routes60.frame w)
def seed (p q : Term) (w z : Bits) :=
  Routes60.seed p q (L (data w)) (R (data z).length (data z))
variable {u p q : Term} {l r : Wd} {k : Nat}
theorem take (b : Bool) (a : At u p q A (b0::l) (slot k b ++ r)) :
    At u p q A l r := by
  cases b with
  | true => exact ra (lb a)
  | false =>
    simp only [slot,List.cons_append,List.append_assoc] at a
    exact ra (pair k (loanB k (lb a)))
theorem same (b : Bool) (a : At u p q A (ask b ++ l) (slot k b ++ r)) :
    At u p q A l r := by
  cases b with
  | true => exact ra (lb (ca (lg a)))
  | false => exact take false a
theorem double (a : At u p q A (g0::l) (slot k false ++ r)) :
    At u p q A (ls k ++ l) r := by
  simp only [slot,List.cons_append,List.append_assoc] at a
  have t := retain (i:=B) (w:=ls k) (lg a)
  exact ra (pair k (loanB k (drainL k t)))
def Fail (u q : Term) := ∃ x, Go u q (d x) ∧ Via x q
theorem drain (z : Bits) (n : Nat) (h : z.length < n)
    (a : At u p q A (ls n ++ l) (R k z)) : Fail u q := by
  induction z generalizing n with
  | nil =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨x,g,_,b⟩ := lb a
      exact ⟨x,g.thenGo ((show Via x q from b).rd x),b⟩
  | cons b z ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [List.length_cons] at h
      exact ih n (by omega) (take (k:=k) b a)
theorem miss (b : Bool) (z : Bits) (h : (rails z).length+2 ≤ k)
    (a : At u p q A (L (rails (b::[])) ++ l) (R k (rails ((!b)::z)))) :
    Fail u q := by
  cases b with
  | true =>
    have t : At u p q A (ls k ++ b0::b0::l) (R k (true::rails z)) :=
      double (k:=k) a
    exact drain _ k (by simp; omega) t
  | false =>
    have t : At u p q A (ls k ++ b0::l) (R k (rails z)) :=
      double (k:=k) (ra (lb a))
    exact drain _ k (by omega) t
theorem equal (v : Bits) (a : At u p q A (L v) (R k v)) : ∃ x, Go u p (t x) ∧ Next x p ∧ Via x q := by
  induction v with
  | nil =>
    obtain ⟨x,g,b,c⟩ := a
    exact ⟨x,g.thenGo ((show Next x p from b) x),b,c⟩
  | cons b v ih => exact ih (same (k:=k) b a)
theorem skip (b : Bool) (w z : Bits)
    (a : At u p q A (L (rails (b::w))) (R k (rails (b::z)))) :
    At u p q A (L (rails w)) (R k (rails z)) :=
  same (k:=k) (!b) (l:=L (rails w)) (r:=R k (rails z))
    (same (k:=k) b (l:=ask (!b) ++ L (rails w)) (r:=slot k (!b) ++ R k (rails z)) a)
theorem mismatch (b : Bool) (w z : Bits) (h : (rails ((!b)::z)).length ≤ k)
    (a : At u p q A (L (rails (b::w))) (R k (rails ((!b)::z)))) :
    Fail u q := by
  apply miss (k:=k) (l:=L (rails w)) b z
  · simpa only [rails,List.length_cons] using h
  · cases b <;> exact a
theorem different (w z : Bits) (ne : w ≠ z) (h : (data z).length ≤ k)
    (a : At u p q A (L (data w)) (R k (data z))) : Fail u q := by
  induction w generalizing z with
  | nil =>
    cases z with
    | nil => contradiction
    | cons c z => exact mismatch true [] (c::Routes60.frame z) h a
  | cons b w ih =>
    cases z with
    | nil => exact mismatch false (b::Routes60.frame w) [] h a
    | cons c z =>
      have t := skip (k:=k) false (b::Routes60.frame w) (c::Routes60.frame z) a
      simp only [data,Routes60.frame,rails,List.length_cons] at h
      by_cases e : c = b
      · subst c
        exact ih z (fun f => ne (by rw [f])) (by unfold data; omega)
          (skip b (Routes60.frame w) (Routes60.frame z) t)
      · have d : c = !b := by cases b <;> cases c <;> simp_all
        rw [d] at t
        exact mismatch b (Routes60.frame w) (Routes60.frame z)
          (by simp only [rails,List.length_cons]; omega) t
theorem dispatch (p q : Term) (w z : Bits) :
    (w = z → ∃ x, Go (seed p q w z) p (t x) ∧ Next x p ∧ Via x q) ∧
    (w ≠ z → ∃ x, Go (seed p q w z) q (d x) ∧ Via x q) := by
  constructor
  · intro h
    subst z
    exact equal (k:=(data w).length) (data w) (start _ _ _ _)
  · intro h
    exact different w z h (Nat.le_refl _) (start _ _ _ _)
theorem closed (w z : Bits) (hp : Indexed.pure p = true) (hq : Indexed.pure q = true) :
    Indexed.pure (seed p q w z) = true := by
  have add (a x : Term) (ha : Indexed.pure a = true) (hx : Indexed.pure x = true) :
      Indexed.pure (cell a x) = true := by
    simp only [cell,delta,t,Indexed.pure,ha,hx]; decide
  have aa : Indexed.pure a0 = true := by decide
  have ll (v : Bits) : Indexed.pure (cells (L v) p) = true := by
    induction v with
    | nil => exact hp
    | cons b v ih =>
      cases b
      · exact add b0 _ (by decide) ih
      · exact add g0 _ (by decide) (add b0 _ (by decide) ih)
  have pay (i : Nat) (x : Term) (h : Indexed.pure x = true) :
      Indexed.pure (make (ls i) x) = true := by
    induction i generalizing x with
    | zero => exact h
    | succ i ih =>
      apply ih (install x (row b0))
      simp only [row,install,Indexed.pure,h]; decide
  have pad (i : Nat) (r : Wd) (h : Indexed.pure (cells r q) = true) :
      Indexed.pure (cells (Indexed.os i ++ r) q) = true := by
    induction i with
    | zero => exact h
    | succ i ih => exact add a0 _ aa ih
  have rr (i : Nat) (v : Bits) : Indexed.pure (cells (R i v) q) = true := by
    induction v with
    | nil => exact hq
    | cons b v ih =>
      cases b
      · simp only [R,List.flatMap_cons,slot,List.cons_append,List.append_assoc]
        exact add (loan i) _ (pay i pop (by decide)) (pad i (a0::R i v) (add a0 _ aa ih))
      · exact add a0 _ aa ih
  simp only [seed,Routes60.seed,plain,t,Indexed.pure,ll,rr]
  decide
#print axioms dispatch
#print axioms closed
inductive Plan
 | stop (i : Nat)
 | compare (a b : Bits) (yes no : Plan)
def compile : Plan → Term
 | .stop i => flag i
 | .compare a b y n => seed (compile y) (compile n) a b
def eval : Plan → Nat
 | .stop i => i
 | .compare a b y n => if a = b then eval y else eval n
theorem purePlan (c : Plan) : Indexed.pure (compile c) = true := by
  induction c with
  | stop i =>
    match i with
    | 0 => decide
    | 1 => decide
    | _+2 => rfl
  | compare a b y n f g => exact closed _ _ f g
theorem head (c : Plan) (r : W) :
    Hit Steps (target (eval c)) (plug (compile c) r) := by
  induction c generalizing r with
  | stop i => exact ⟨r,.refl _⟩
  | compare a b y n f g =>
    obtain ⟨ok,bad⟩ := dispatch (compile y) (compile n) a b
    unfold eval compile
    split <;> rename_i h
    · obtain ⟨x,⟨_,u⟩,_⟩ := ok h
      obtain ⟨l,v⟩ := u r
      have j := sound v
      rw [treeSp,treeSp] at j
      obtain ⟨suffix1,d1⟩ := f (t x::l)
      exact ⟨suffix1,compose j d1⟩
    · obtain ⟨x,⟨_,u⟩,_⟩ := bad h
      obtain ⟨l,v⟩ := u r
      have j := sound v
      rw [treeSp,treeSp] at j
      obtain ⟨suffix1,d1⟩ := g (d x::l)
      exact ⟨suffix1,compose j d1⟩
theorem output (c : Plan) (r : W) (j : Nat) :
    Hit Serial (target j) (plug (compile c) r) ↔ mark j = mark (eval c) := by
  have b := head c r
  rw [serialHit (rigid j)]
  constructor
  · intro p
    exact unique ((reflectHit (rigid j)).mpr p) ((reflectHit (rigid _)).mpr b)
  · intro p
    unfold target at b ⊢
    rw [p]
    exact b
def search (w : Bits) : List Bits → Plan
 | [] => .stop 0
 | z::zs => .compare w z (.stop 1) (search w zs)
theorem member (w : Bits) (zs : List Bits) :
    eval (search w zs) = if w ∈ zs then 1 else 0 := by
  induction zs with
  | nil => simp [search,eval]
  | cons z zs ih =>
    by_cases h : w = z <;> simp [search,eval,h,ih]
#print axioms purePlan
#print axioms head
#print axioms output
#print axioms member
end Branch
