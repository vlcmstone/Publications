import RelayHold

/- Homogeneous A words. Their length on the wire, their left emission
   and their right consumption are different quantities. -/
namespace Fixed50.Reserves
open Bare Bare.Tree Relay Input
open Packets (a b)
open Machine (Eval Large)
open Segment (Seg)
open Digits (Skip)
open Homogeneous (Forest cost render)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {x : Tree} {u w v z l r o : List Tree} {i j m n : Nat} {d : Bool}

inductive Blank : Nat → List Tree → Prop where
  | nil : Blank 0 []
  | cons {x : Tree} {z w : List Tree} {m n : Nat} : Seg x [] [] A [] z → Blank m z → Blank n w →
      Blank (m+1+n) (x::w)

theorem Blank.join (h : Blank m u) (k : Blank n w) : Blank (m+n) (u++w) := by
  induction h with
  | nil => rw [Nat.zero_add]; exact k
  | cons a b _ _ ih => rw [Nat.add_assoc]; exact .cons a b ih

theorem Blank.skip (h : Blank n w) : Skip w n := by
  induction h with
  | nil => intro l r d o e; exact e
  | @cons x z w m n s _ _ a c =>
    intro l r d o e
    change Eval A (b (m+1+n) ++ l) (x::(w++r)) d o
    rw [b,List.replicate_add,List.replicate_succ,List.append_assoc,List.cons_append]
    exact .left (.right (s _ _ (a _ _ (c l r e))))

theorem Blank.exit (h : Blank n (x::w)) (r : List Tree) :
    ∃ o, Eval x [] (w++r) false o := by
  cases h with
  | cons s => exact ⟨_,s [] _ (.miss _)⟩

theorem Blank.absent (h : Blank n w) (j : Nat) (k : j<n) (r : List Tree) :
    ∃ o, Eval A (b j ++ [G,B]) (w++r) false o := by
  induction h generalizing j r with
  | nil => omega
  | @cons x z w m n s hz hw a c =>
    cases j with
    | zero =>
      have f : ∃ o, Eval B [] (z++(x::(w++r))) false o := by
        cases z with
        | nil =>
          obtain ⟨o,q⟩ := (Blank.cons s hz hw).exit r
          exact ⟨o,.right q⟩
        | cons y ys =>
          obtain ⟨o,q⟩ := hz.exit (x::(w++r))
          exact ⟨o,.right q⟩
      obtain ⟨o,q⟩ := f
      exact ⟨o,.left (.peek (s [B] _ (.left q)))⟩
    | succ j =>
      have f : ∃ o, Eval A (b j ++ [G,B]) (z++(w++r)) false o := by
        by_cases e : j < m
        · exact a j e (w++r)
        obtain ⟨o,q⟩ := c (j-m) (by omega) r
        rw [show j=m+(j-m) by omega,b,List.replicate_add,List.append_assoc]
        exact ⟨o,hz.skip _ _ q⟩
      obtain ⟨o,q⟩ := f
      rw [b,List.replicate_succ]
      exact ⟨o,.left (.right (s _ _ q))⟩

def Emit (n : Nat) (w : List Tree) : Prop :=
  ∃ z, Blank n z ∧ Seg A w [] A [] z

theorem Emit.join (h : Emit m u) (k : Emit n w) : Emit (m+n) (u++w) := by
  obtain ⟨z,f,g⟩ := h
  obtain ⟨y,a,c⟩ := k
  rw [Nat.add_comm]
  refine ⟨y++z,a.join f,?_⟩
  intro l r d o e
  change Eval A l ((y++z)++r) d o at e
  change Eval A ((u++w)++l) r d o
  rw [List.append_assoc] at e ⊢
  exact g _ _ (c _ _ e)

theorem literals (n : Nat) : Blank n (a n) ∧ Emit 0 (a n) ∧ Large (a n) := by
  induction n with
  | zero =>
    exact ⟨.nil,⟨[],.nil,by intro _ _ _ _ h; exact h⟩,fun _ e => by cases e⟩
  | succ n ih =>
    obtain ⟨q,⟨z,h,t⟩,f⟩ := ih
    rw [a,List.replicate_succ,Nat.add_comm n 1]
    refine ⟨.cons (z:=[]) (by intro _ _ _ _ e; exact e) .nil q,
      ⟨z,h,?_⟩,fun y e => ?_⟩
    · intro l r d o e
      exact .left (t l r e)
    · rcases List.mem_cons.mp e with rfl|e
      · exact Engine.base
      · exact f y e

def Credit (n : Nat) (w : List Tree) :=
  Large w ∧ ∃ i j, i+j=n ∧ Blank i w ∧ Emit j w

theorem Credit.join (h : Credit m u) (k : Credit n w) : Credit (m+n) (u++w) := by
  obtain ⟨f,i,j,e,a,c⟩ := h
  obtain ⟨g,i',j',e',a',c'⟩ := k
  exact ⟨fun x h => (List.mem_append.mp h).elim (f x) (g x),
    i+i',j+j',by omega,a.join a',c.join c'⟩

theorem Credit.release (h : Credit n w) :
    ∃ z, Blank n z ∧ Seg (op A w) [] [] A [] z := by
  obtain ⟨f,i,j,rfl,a,z,c,t⟩ := h
  rw [Nat.add_comm]
  refine ⟨z++w,c.join a,?_⟩
  intro l r d o e
  change Eval A l ((z++w)++r) d o at e
  rw [List.append_assoc] at e
  exact Machine.install Engine.base f (t _ _ e)

theorem Credit.box (h : Credit n w) :
    Blank (n+1) [op A w] ∧ Emit n [op A w] ∧ Large [op A w] := by
  obtain ⟨z,c,t⟩ := h.release
  refine ⟨.cons t c .nil,⟨z,c,?_⟩,?_⟩
  · intro l r d o e
    exact .left (t l r e)
  · intro x e
    have := List.mem_singleton.mp e
    subst x
    exact ⟨Well.make Well.aa (fun y m => (h.1 y m).1),Bank.opA _⟩

theorem forest (p : Forest) : Credit (cost p) (render A p) := by
  induction p with
  | nil => exact ⟨(fun _ h => by cases h),0,0,rfl,.nil,[],.nil,by intro _ _ _ _ h; exact h⟩
  | cons c t hc ht =>
    obtain ⟨b,e,f⟩ := hc.box
    have g : Credit (1+2*cost c) [op A (render A c)] :=
      ⟨f,cost c+1,cost c,by omega,b,e⟩
    exact g.join ht

theorem compressed (n : Nat) : Credit n (mass A n) := by
  have g := forest (Homogeneous.compress n)
  rw [Homogeneous.compiled,Homogeneous.weight] at g
  exact g

theorem plain (n : Nat) : Credit n (a n) := by
  obtain ⟨u,v,f⟩ := literals n
  exact ⟨f,n,0,rfl,u,v⟩

#print axioms Fixed50.Reserves.Blank.skip
#print axioms Fixed50.Reserves.Blank.absent
#print axioms Fixed50.Reserves.Credit.release
#print axioms Fixed50.Reserves.compressed
end Fixed50.Reserves
