import Bank49
namespace Bank49
open Return47 Head45 Head45.Term
def put (g : Term) : Nat → Term → Term
  | 0,f => f
  | n+1,f => install (put g n f) (row g)
theorem putGo (g : Term) (i : Nat) (f x : Term) :
    Go (put g i f ⬝ x) f (rep g i x) := by
  induction i generalizing x with
  | zero => exact ⟨0,fun _ => ⟨_,rfl⟩⟩
  | succ i ih =>
    have k : Go (put g (i+1) f ⬝ x) (put g i f) (cell g x) := ⟨6,fun _ => ⟨_,rfl⟩⟩
    have e : rep g i (cell g x) = rep g (i+1) x := by
      clear ih k
      induction i <;> simp_all [rep]
    rw [← e]
    exact k.thenGo (ih _)
def trial (i : Nat) := install (put pop i pop) (rows o)
theorem trialGo (i : Nat) (x : Term) : Go (trial i ⬝ x) pop (probe i x) := by
  have k : Go (trial i ⬝ x) (put pop i pop) (K o x) := ⟨6,fun _ => ⟨_,rfl⟩⟩
  exact k.thenGo (putGo _ _ _ _)
def stack (i : Nat) : Nat → Term → Term
  | 0,x => x
  | j+1,x => K (trial (i+1)) (stack (i+1) j x)
def buildTests (i : Nat) : Nat → Term → Term
  | 0,f => f
  | j+1,f => buildTests (i+1) j (install f (rows (trial (i+1))))
theorem buildGo (i j : Nat) (f x : Term) :
    Go (buildTests i j f ⬝ x) f (stack i j x) := by
  induction j generalizing i f with
  | zero => exact ⟨0,fun _ => ⟨_,rfl⟩⟩
  | succ j ih => exact (ih (i+1) (install f (rows (trial (i+1))))).thenGo ⟨6,fun _ => ⟨_,rfl⟩⟩
variable {p h x y : Term} {n i : Nat}
theorem stackD (u : D p h n x) (i j : Nat) : D p h n (stack i j x) := by
  induction j generalizing i with
  | zero => exact u
  | succ j ih => exact kd (ih (i+1)) _
def Scan (p h : Term) (n i j : Nat) (x a : Term) :=
  if n ≤ i+j then Answer p h n a else ∃ z, Go a x (t z) ∧ D p h n z
theorem scan (u : D p h n x) (lo : i ≤ n) (j : Nat)
    (v : D p h n y) (rt : Back y (stack i j x)) :
    Scan p h n i j x (trial i ⬝ y) := by
  induction j generalizing i y with
  | zero =>
    unfold Scan
    split <;> rename_i cond
    · have eq : n = i := Nat.le_antisymm cond lo
      subst n
      exact before (trialGo _ _) (exactTest v)
    · obtain ⟨z,g,k⟩ := greater v (Nat.lt_of_not_ge cond)
      exact ⟨z,((trialGo _ _).thenGo g).thenGo (rt z),k⟩
  | succ j ih =>
    by_cases e : n = i
    · subst n
      unfold Scan
      rw [ite_eq_left (Nat.le_add_right _ _)]
      exact before (trialGo _ _) (exactTest v)
    let b := stack (i+1) j x
    have ub : D p h n b := stackD u _ _
    obtain ⟨z,g,_⟩ := greater v (Nat.lt_of_le_of_ne lo (Ne.symm e))
    have l : Go (K (trial (i+1)) b ⬝ t z) (trial (i+1)) (H b z) := ⟨11,fun _ => ⟨_,rfl⟩⟩
    have q := (((trialGo i _).thenGo g).thenGo (rt z)).thenGo l
    have a := ih (i:=i+1) (Nat.lt_of_le_of_ne lo (Ne.symm e)) (hd ub z) (ht b z)
    unfold Scan at a ⊢
    rw [show i+(j+1) = i+1+j by rw [Nat.add_right_comm i 1 j, Nat.add_assoc]]
    split at a <;> rename_i cond
    · rw [ite_eq_left cond]; exact before q a
    · rw [ite_eq_right cond]
      obtain ⟨w,f,k⟩ := a
      exact ⟨w,q.thenGo f,k⟩
def body (j : Nat) := put pop (j+1) (buildTests 0 j (trial 0))
def prog (j : Nat) := perm (body j)
theorem runLoop (j n : Nat) (u : D p h n x) (rt : Back x (prog j)) :
    Answer p h (n % (j+1)) (prog j ⬝ t x) := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    let b := relay x
    let r := rep pop (j+1) b
    have db : D p h n b := forward (fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩) u
    have rb : Back b (prog j) := by
      intro v
      have g : Go (b ⬝ t v) x (t v) := ⟨11,fun _ => ⟨_,rfl⟩⟩
      exact g.thenGo (rt _)
    have dr : D p h n r := skips db _
    have f : Go (prog j ⬝ t x) (body j) b := ⟨3,fun _ => ⟨_,rfl⟩⟩
    have g := (f.thenGo (putGo _ _ _ _)).thenGo (buildGo 0 j (trial 0) r)
    have z := scan dr (Nat.zero_le n) j (stackD dr 0 j) (fun _ => ⟨0,fun _ => ⟨_,rfl⟩⟩)
    unfold Scan at z
    split at z <;> rename_i cond
    · rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le (by simpa using cond) : n < j+1)]
      exact before g z
    · obtain ⟨w,l,k⟩ := z
      have le : j+1 ≤ n := Nat.lt_of_not_ge (by simpa using cond)
      have k' : D p h (n-(j+1)+(j+1)) w := by rwa [Nat.sub_add_cancel le]
      obtain ⟨a,m,d1,t1⟩ := withdraw (j+1) (n-(j+1)) k' b
      have res := ih (n-(j+1)) (Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos j) le) (Nat.succ_pos _)) d1
        (fun v => (t1 (Nat.succ_pos _) v).thenGo (rb _))
      rw [Nat.mod_eq_sub_mod le]
      exact before (((g.thenGo l).thenGo m).thenGo (rb a)) res
def seed (j n : Nat) (p h : Term) := o ⬝ plain (prog j) (rep o n (cap p h))
theorem remainder (j n : Nat) (p h : Term) :
    Answer p h (n % (j+1)) (seed j n p h) := by
  let y := plain (prog j) (rep o n (cap p h))
  have g : Go (seed j n p h) (prog j) (t y) := ⟨10,fun _ => ⟨_,rfl⟩⟩
  exact before g (runLoop j n (forward (plainVia _ _).rd (bank p h n)) (plainT _ _))
#print axioms remainder
end Bank49
