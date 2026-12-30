import Borrow
namespace Position
open Head45 Head45.Term Return47 Routes60 Dir Cycle Anchor Borrow
set_option maxHeartbeats 4000000
abbrev St := Anchor.State
def peak : Wd → Nat
 | [] => 0
 | x::r => max (size x) (peak r)
theorem bound (r : Wd) (k : Nat) : count k r = 0 ↔ peak r < k ∨ (r = [] ∧ k = 0) := by
  induction r with
  | nil => simp [count,peak]; omega
  | cons x r ih =>
    rw [count,peak,Nat.add_eq_zero_iff,ih]
    simp only [List.cons_ne_nil,false_and,or_false]
    split <;> omega
theorem countDown {a b : St} {k : Nat} (h : Path a b) (e : total (k+1) a = 0) :
    total k b ≤ total k a := by
  induction h with
  | refl => exact Nat.le_refl _
  | more s p ih =>
    exact Nat.le_trans (ih (ceiling (.more s (.refl _)) e))
      (drop s (Nat.le_of_lt_succ (top s e))).1
theorem suffix {a b : St} {k : Nat} {t : Wd} (h : Path a b)
    (e : total (k+1) a = 0) (f : total k b = total k a)
    (u : ∃ w, a.l = w ++ t ∧ count k w > 0) :
    ∃ v, b.l = v ++ t := by
  induction h with
  | refl => obtain ⟨w,g,_⟩ := u; exact ⟨w,g⟩
  | @more a b c s p ih =>
    have e1 := ceiling (Path.more s (.refl _)) e
    have d := countDown p e1
    have z := Nat.le_of_lt_succ (top s e)
    have m := drop s z
    have eq : total k b = total k a := by omega
    apply ih e1 (by omega)
    obtain ⟨w,g,h⟩ := u
    cases s with
    | left i l a r =>
      change op i l :: a = w ++ t at g
      cases w with
      | nil => simp [count] at h
      | cons x w =>
        rw [List.cons_append,List.cons.injEq] at g
        have lt : size (op i l) < k := by
          change size (op i l) ≤ k at z
          have a1 : size (op i l) ≠ k := by
            intro eq1
            have bad := (hold (Step.left i l a r) eq1 eq).1
            cases bad
          omega
        rw [← g.1,count,ite_eq_right (Nat.not_le_of_lt lt)] at h
        exact ⟨l++w,by simp [g.2],by rw [Anchor.add]; omega⟩
    | right i l a r =>
      change a = w ++ t at g
      exact ⟨l++w,by simp [g],by rw [Anchor.add]; omega⟩
    | keep i l a r =>
      change a = w ++ t at g
      exact ⟨l++w,by simp [g],by rw [Anchor.add]; omega⟩
theorem tailEq {a b x y : Wd} (e : a ++ x = b ++ y) (l : x.length = y.length) :
    x = y := by
  have t := congrArg List.length e
  simp only [List.length_append] at t
  have q := congrArg (List.drop a.length) e
  have g : a.length = b.length := by omega
  rw [List.drop_left,g,List.drop_left] at q
  exact q
theorem obstruction (Z X r : Wd) (i j : Dir)
    (diff : X ++ Z ≠ Z ++ X)
    (zero : Path ⟨i,Z,r⟩ ⟨j,X,r⟩)
    (two : Path ⟨i,X ++ (X ++ Z),r⟩ ⟨j,Z ++ (Z ++ X),r⟩) :
    max (peak Z) (peak X) < peak r := by
  let k := max (peak Z) (peak X)
  apply Nat.lt_of_not_ge
  intro small
  have z : count (k+1) Z = 0 := (bound _ _).mpr (.inl (by unfold k; omega))
  have x : count (k+1) X = 0 := (bound _ _).mpr (.inl (by unfold k; omega))
  have y : count (k+1) r = 0 := (bound _ _).mpr (.inl (by unfold k; omega))
  have a := countDown (k:=k) zero (by simp [total,z,y])
  have e : total (k+1) ⟨i,X ++ (X ++ Z),r⟩ = 0 := by simp [total,Anchor.add,x,y,z]
  have b := countDown (k:=k) two e
  simp only [total,Anchor.add] at a b
  have p : 0 < count k X := by
    apply Nat.lt_of_not_ge
    intro h
    have d := (bound X k).mp (by omega)
    have f := (bound Z k).mp (by omega)
    unfold k at d f
    rcases d with d|⟨rfl,_⟩ <;> rcases f with f|⟨rfl,_⟩ <;> first | omega | simp at diff
  obtain ⟨v,u⟩ := suffix (k:=k) (t:=X++Z) two e
    (by simp only [total,Anchor.add]; omega) ⟨X,rfl,p⟩
  apply diff
  exact tailEq (a:=v) (b:=Z) u.symm (by simp [Nat.add_comm])
#print axioms obstruction
end Position
namespace Position
open Head45 Head45.Term Return47 Routes60 Dir Cycle Anchor Borrow
-- A finite trace whose retained calls have rank at most k.
inductive Limited (k : Nat) : St → St → Prop
 | refl (a) : Limited k a a
 | more {a b c} : Step a b → (a.mode = C → rank a ≤ k) → Limited k b c → Limited k a c
inductive Trace (k n : Nat) : St → St → Prop
 | refl (a) : Trace k n a a
 | more {a b c} : Step a b → (a.mode = C → rank a ≤ k) → rank a ≤ n →
      Trace k n b c → Trace k n a c
variable {a b : St} {n k : Nat}
theorem baseBound (h : Limited k a b) (e : total (n+1) a = 0) : Trace k n a b := by
  induction h with
  | refl => exact .refl _
  | more s g _ ih => exact .more s g (Nat.le_of_lt_succ (top s e)) (ih (ceiling (.more s (.refl _)) e))
theorem down (h : Trace k n a b) : total n b ≤ total n a := by
  induction h with
  | refl => exact Nat.le_refl _
  | more s _ z _ ih => exact Nat.le_trans ih (drop s z).1
theorem peel (h : Trace k (n+1) a b) (l : k ≤ n) (eq : total (n+1) b = total (n+1) a) :
    Trace k n a b := by
  induction h with
  | refl => exact .refl _
  | @more a b c s g z t ih =>
    have u := down t
    have d := (drop s z).1
    have v : total (n+1) b = total (n+1) a := by omega
    refine .more s g ?_ (ih (by omega))
    by_cases q : rank a = n+1
    · have := g (hold s q v).1
      omega
    omega
theorem trim (h : Limited k a b) (e : ∀ n, k < n → total n b = total n a) :
    Trace k k a b := by
  let j := mass a.l + mass a.r
  have t : total (k+j+1) a = 0 := by
    unfold total
    rw [empty _ _ (by unfold j; omega),empty _ _ (by unfold j; omega)]
  suffices ∀ d, Trace k (k+d) a b → Trace k k a b from this j (baseBound h t)
  intro d
  induction d with
  | zero => exact fun g => g
  | succ d ih => exact fun g => ih (peel g (by omega) (e _ (by omega)))
theorem protectedTail {a b : St} {k : Nat} {t : Wd} (h : Trace k k a b)
    (f : total k b = total k a)
    (u : ∃ w, a.l = w ++ t ∧ count k w > 0) :
    ∃ v, b.l = v ++ t := by
  induction h with
  | refl => obtain ⟨w,g,_⟩ := u; exact ⟨w,g⟩
  | @more a b c s _ z p ih =>
    have d := down p
    have m := drop s z
    have eq : total k b = total k a := by omega
    apply ih (by omega)
    obtain ⟨w,g,h⟩ := u
    cases s with
    | left i l a r =>
      change op i l :: a = w ++ t at g
      cases w with
      | nil => simp [count] at h
      | cons x w =>
        rw [List.cons_append,List.cons.injEq] at g
        have lt : size (op i l) < k := by
          change size (op i l) ≤ k at z
          have a1 : size (op i l) ≠ k := by
            intro eq1
            have bad := (hold (Step.left i l a r) eq1 eq).1
            cases bad
          omega
        rw [← g.1,count,ite_eq_right (Nat.not_le_of_lt lt)] at h
        exact ⟨l++w,by simp [g.2],by rw [Anchor.add]; omega⟩
    | right i l a r =>
      change a = w ++ t at g
      exact ⟨l++w,by simp [g],by rw [Anchor.add]; omega⟩
    | keep i l a r =>
      change a = w ++ t at g
      exact ⟨l++w,by simp [g],by rw [Anchor.add]; omega⟩
theorem active (Z X r : Wd) (i j : Dir)
    (diff : X ++ Z ≠ Z ++ X)
    (zero : Limited (max (peak Z) (peak X)) ⟨i,Z,r⟩ ⟨j,X,r⟩)
    (two : Limited (max (peak Z) (peak X)) ⟨i,X ++ (X ++ Z),r⟩ ⟨j,Z ++ (Z ++ X),r⟩) :
    False := by
  let k := max (peak Z) (peak X)
  have z (n : Nat) (h : k < n) : count n Z = 0 := (bound _ _).mpr (.inl (by unfold k at h; omega))
  have x (n : Nat) (h : k < n) : count n X = 0 := (bound _ _).mpr (.inl (by unfold k at h; omega))
  have a := down (trim zero (by intro n h; simp [total,z n h,x n h]))
  have t := trim two (by intro n h; simp [total,Anchor.add,z n h,x n h])
  have b := down t
  change count k X + count k r ≤ count k Z + count k r at a
  change total k _ ≤ total k _ at b
  simp only [total,Anchor.add] at b
  have p : 0 < count k X := by
    apply Nat.lt_of_not_ge
    intro h
    have d := (bound X k).mp (by omega)
    have f := (bound Z k).mp (by omega)
    unfold k at d f
    rcases d with d|⟨rfl,_⟩ <;> rcases f with f|⟨rfl,_⟩ <;> first | omega | simp at diff
  obtain ⟨v,u⟩ := protectedTail (k:=k) (t:=X++Z) t
    (by simp only [total,Anchor.add]; omega) ⟨X,rfl,p⟩
  apply diff
  exact tailEq (a:=v) (b:=Z) u.symm (by simp [Nat.add_comm])
#print axioms active
end Position
namespace PosRun
open Head45 Head45.Term Return47 Routes60 Dir Indexed Reflection Multi
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
variable {u p q : Term} {l r : Wd}
def ones (n : Nat) := List.replicate n (pay 1)
def pending (n : Nat) := List.replicate n (loan 1)
theorem scan (n : Nat) (a : At u p q A (ones n ++ l) r) :
    At u p q A l (pending n ++ r) := by
  induction n generalizing r with
  | zero => exact a
  | succ n ih =>
    unfold pending
    rw [List.replicate_succ',List.append_assoc]
    exact ih (payA 1 a)
theorem rebuild (n : Nat) (a : At u p q B l (pending n ++ r)) :
    At u p q B (ls n ++ l) r := by
  induction n generalizing l with
  | zero => exact a
  | succ n ih =>
    unfold ls
    rw [List.replicate_succ',List.append_assoc]
    exact ih (loanB 1 a)
theorem carry (n : Nat) (a : At u p q A (ones n ++ b0::pay 1::l) (a0::r)) :
    At u p q A (ls n ++ pay 1::l) r :=
  ra (rebuild n (lb (scan n a)))
def seed (n m : Nat) := Routes60.seed (flag 1) (flag 0) (ones n ++ [b0,pay 1]) (a0::Indexed.os m)
theorem check (n m : Nat) (a : At u (flag 1) (flag 0) A (ls n ++ [pay 1]) (Indexed.os m)) :
    ∃ z, Go u (flag (if n ≤ m then 1 else 0)) z := by
  induction n generalizing m with
  | zero =>
    obtain ⟨z,g,b,_⟩ := payA 1 a
    exact ⟨_,by rw [ite_eq_left (Nat.zero_le m)]; exact g.thenGo ((show Next z (flag 1) from b) z)⟩
  | succ n ih =>
    cases m with
    | zero =>
      obtain ⟨z,g,_,b⟩ := lb a
      exact ⟨_,by rw [ite_eq_right (by omega)]; exact g.thenGo ((show Via z (flag 0) from b).rd z)⟩
    | succ m =>
      simp only [Nat.succ_le_succ_iff]
      exact ih m (ra (lb a))
theorem run (n m : Nat) : ∃ z, Go (seed n m) (flag (if n ≤ m then 1 else 0)) z :=
  check n m (carry n (start _ _ _ _))
theorem closed (n m : Nat) : Indexed.pure (seed n m) = true := by
  have a : Indexed.pure (cells (ones n ++ [b0,pay 1]) (flag 1)) = true := by
    induction n with
    | zero => decide
    | succ n ih =>
      change Indexed.pure (cell (pay 1) (cells (ones n ++ [b0,pay 1]) (flag 1))) = true
      simp only [cell,t,Indexed.pure,ih]; decide
  have b : Indexed.pure (cells (Indexed.os m) (flag 0)) = true := by
    induction m with
    | zero => decide
    | succ m ih =>
      change Indexed.pure (cell a0 (cells (Indexed.os m) (flag 0))) = true
      simp only [cell,t,Indexed.pure,ih]; decide
  simp only [seed,Routes60.seed,plain,t,cells,cell,Indexed.pure,a,b]
  decide
#print axioms carry
#print axioms closed
#print axioms run
theorem output (n m : Nat) (r : W) (j : Nat) :
    Hit Serial (target j) (plug (seed n m) r) ↔ mark j = mark (if n ≤ m then 1 else 0) := by
  obtain ⟨z,⟨_,t⟩⟩ := run n m
  obtain ⟨tail,f⟩ := t r
  have a := sound f
  rw [treeSp,treeSp] at a
  have b : Hit Steps (target (if n ≤ m then 1 else 0)) (plug (seed n m) r) := ⟨z::tail,a⟩
  rw [serialHit (rigid j)]
  constructor
  · intro p
    exact unique ((reflectHit (rigid j)).mpr p) ((reflectHit (rigid _)).mpr b)
  · intro p
    unfold target at b ⊢
    rw [p]
    exact b
#print axioms output
end PosRun
