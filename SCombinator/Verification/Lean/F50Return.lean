import RelayShelter

/- An over-approximation of successful returns. The first pair
   i,j of a replayed operator is arbitrary in the final rule.
   No completeness of a finite automaton is needed. -/
namespace Fixed50.Returns
open Bare Bare.Tree Relay Free LeftmostH
open Relay.Fibre (Live Span)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {a b d t x y p q u v i j : Tree} {n : Nat}
def pair (a b : Tree) := app (app S a) b
def call (a b x : Tree) := app (pair a b) x
def D (a : Tree) := 2 ≤ ar a
def P (a : Tree) := ∃ d, D d ∧ a=app S d

theorem ne (k : D a) : a ≠ S := by intro e; subst a; simp [D,ar] at k
theorem two (k : a ≠ S) (b : Tree) : D (app a b) := by
  cases a with
  | S => contradiction
  | app => simp [D,ar]
theorem preserve (h : Step a b) (g : D a) : D b := by
  induction h with
  | here => simp [D,ar]
  | right => exact g
  | @left x z y e ih =>
    by_cases wide : D x
    · exact two (ne (ih wide)) _
    · have eq := deficient e (by unfold D at wide; omega)
      simpa only [D,ar,eq] using g

theorem halt (k : D t) (e : H t = none) : ∃ a b, t = pair a b := by
  cases t with
  | S => simp [D,ar] at k
  | app t b =>
    cases t with
    | S => simp [D,ar] at k
    | app f a =>
      cases f with
      | S => exact ⟨_,_,rfl⟩
      | app l r =>
        obtain ⟨_,q,_⟩ := active (app (app (app l r) a) b) (by simp [ar])
        rw [e] at q
        contradiction

theorem separate (k : D t) (g : orbit (app t x) n = some (pair p q)) :
    ∃ r s i j, n=r+s ∧ orbit t r=some (pair i j) ∧
      orbit (call i j x) s=some (pair p q) := by
  induction n generalizing t with
  | zero =>
    change some (app t x)=some (app (app S p) q) at g
    cases g
    simp [D,ar] at k
  | succ n ih =>
    cases h : H t with
    | none =>
      obtain ⟨a,b,rfl⟩ := halt k h
      exact ⟨0,n+1,a,b,(Nat.zero_add _).symm,rfl,g⟩
    | some z =>
      have f : H (app t x)=some (app z x) := (Growth.delta h [x]).1
      rw [Free.shift f] at g
      obtain ⟨r,s,i,j,eq,a,b⟩ := ih (preserve (headStep h) k) g
      exact ⟨r+1,s,i,j,by omega,by rw [Free.shift h]; exact a,b⟩

inductive R : Tree → Tree → Tree → Tree → Tree → Prop where
  | leaf (b x : Tree) : R S b x x (app b x)
  | unary {d b x p q : Tree} :
      R d x (app b x) p q → R (app S d) b x p q
  | wide {a b x p q i j u v : Tree} :
      D a → R i j x u v → R u v (app b x) p q → R a b x p q

theorem inclusion (g : orbit (call a b x) n = some (pair p q)) : R a b x p q := by
  induction n using Nat.strongRecOn generalizing a b x p q with
  | ind n ih =>
    cases n with
    | zero =>
      change some (app (app (app S a) b) x)=some (app (app S p) q) at g
      simp at g
    | succ n =>
      have first : H (call a b x)=some (app (app a x) (app b x)) := rfl
      rw [Free.shift first] at g
      cases a with
      | S =>
        have only (m : Nat) : orbit (pair x (app b x)) (m+1)=none := by
          induction m with
          | zero => rfl
          | succ m hm => rw [orbit,hm]; rfl
        cases n with
        | zero =>
          change some (app (app S x) (app b x))=some (app (app S p) q) at g
          cases g
          exact .leaf _ _
        | succ m =>
          change orbit (pair x (app b x)) (m+1)=_ at g
          rw [only] at g
          contradiction
      | app f t =>
        cases f with
        | S => exact .unary (ih n (Nat.lt_succ_self n) g)
        | app l r =>
          have k : D (app (app l r) t) := by simp [D,ar]
          obtain ⟨n₁,n₂,u,v,split,e,d⟩ := separate (two (ne k) x) g
          obtain ⟨n₃,n₄,i,j,eq,_,w⟩ := separate k e
          exact .wide k (ih n₄ (by omega) w) (ih n₂ (by omega) d)

theorem second (r : R a b x p q) : q ≠ S := by
  induction r with
  | leaf => simp
  | unary _ ih => exact ih
  | wide _ _ _ _ ih => exact ih

theorem return_shape (r : R a b x p q) (h : a ≠ S) (k : x ≠ S) :
    D p ∨ (b=S ∧ p=app S x) := by
  induction r with
  | leaf => contradiction
  | @unary d b x p q r ih =>
    cases d with
    | S =>
      cases r with
      | leaf =>
        by_cases e : b=S
        · exact .inr ⟨e,by rw [e]⟩
        · exact .inl (two e _)
      | wide w => simp [D,ar] at w
    | app =>
      rcases ih (by simp) (by simp) with e|e
      · exact .inl e
      · exact (k e.1).elim
  | @wide a b x p q i j u v w r s l t =>
    have big : u ≠ S := by
      by_cases e : i=S
      · subst i
        cases r with
        | leaf => exact k
        | wide h => simp [D,ar] at h
      rcases l e k with z|z
      · exact ne z
      · rw [z.2]; simp
    rcases t big (by simp) with e|e
    · exact .inl e
    · exact (second r e.1).elim

theorem blocked_pair (r : R a b x p q) (j : b ≠ S)
    (k : D a ∧ D x ∨ P a ∧ x ≠ S) : False := by
  induction r with
  | leaf =>
    rcases k with ⟨d,_⟩|⟨⟨_,_,e⟩,_⟩
    · simp [D,ar] at d
    · contradiction
  | @unary d b x p q r ih =>
    rcases k with ⟨z,_⟩|⟨⟨v,h,e⟩,s⟩
    · simp [D,ar] at z
    cases e
    exact ih s (.inl ⟨h,two j x⟩)
  | @wide a b x p q i m u v d r s _ ih =>
    rcases k with ⟨_,t⟩|⟨⟨l,_,e⟩,_⟩
    · have vne := second r
      apply ih vne
      by_cases e : i=S
      · subst i
        cases r with
        | leaf => exact .inl ⟨t,two j x⟩
        | wide h => simp [D,ar] at h
      rcases return_shape r e (ne t) with h|h
      · exact .inl ⟨h,two j x⟩
      · exact .inr ⟨⟨x,t,h.2⟩,by simp⟩
    · subst a; simp [D,ar] at d

theorem keepsGoing (k : D a) (bad : ∀ n p q, orbit a n ≠ some (pair p q)) : Live a := by
  intro n
  induction n with
  | zero => exact ⟨_,rfl⟩
  | succ n ih =>
    obtain ⟨b,e⟩ := ih
    cases g : H b with
    | some u => exact ⟨u,by rw [orbit,e]; exact g⟩
    | none =>
      have z (m : Nat) {t : Tree} (p : orbit a m=some t) : D t := by
        induction m generalizing t with
        | zero => simp [orbit] at p; subst t; exact k
        | succ m ih =>
          rw [orbit] at p
          cases f : orbit a m with
          | none => rw [f] at p; contradiction
          | some v =>
            rw [f] at p
            exact preserve (headStep (show H v=some t from p)) (ih f)
      obtain ⟨p,q,rfl⟩ := halt (z n e) g
      exact (bad n p q e).elim

theorem inst_productive (k : D t) (b : u ≠ S) (d : x ≠ S) :
    Live (app (Input.I t [u]) x) := by
  change Live (call (app S t) u x)
  apply keepsGoing (by simp [call,pair,D,ar])
  intro n p q e
  exact blocked_pair (inclusion e) b (.inr ⟨⟨t,k,rfl⟩,d⟩)

theorem arm (p r : Tree) : Live (BinaryShell.seed p r) :=
  inst_productive (t:=BinaryShell.A) (u:=BinaryShell.top p) (x:=BinaryShell.data r)
    (by simp [D,ar,BinaryShell.A]) (by simp [BinaryShell.top]) (by simp [BinaryShell.data])

#print axioms Fixed50.Returns.preserve
#print axioms Fixed50.Returns.halt
#print axioms Fixed50.Returns.separate
#print axioms Fixed50.Returns.inclusion
#print axioms Fixed50.Returns.second
#print axioms Fixed50.Returns.return_shape
#print axioms Fixed50.Returns.blocked_pair
#print axioms Fixed50.Returns.keepsGoing
#print axioms Fixed50.Returns.inst_productive
#print axioms Fixed50.Returns.arm
end Fixed50.Returns
