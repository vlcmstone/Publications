import Rank
namespace Strict
open Head45 Head45.Term Return47
abbrev Word := List Bool
abbrev State := Nat × Word
def source (a : Nat → Word) (p : Nat) : State → State
  | (i,[]) => (i,[])
  | (i,b::r) => ((i+1)%p,r ++ if b then a i else [])
def stops (f : State → State) (s : State) := ∃ n, (Cursor.run f n s).2 = []
def A := source (fun i => if i = 0 then [true] else if i = 1 then [] else [false,true]) 3
def B := source (fun i => if i = 0 then [] else [false,true]) 2
def a : Word := [true,false,true]
def b : Word := [true,true,false]
def c : Word := [false,false,true,false]
def d : Word := [false,true,false,false]
theorem liveA : ¬ stops A (0,a) := by
  have inv (n : Nat) : Cursor.run A n (0,a) = (0,a) ∨
      Cursor.run A n (0,a) = (1,[false,true,true]) ∨ Cursor.run A n (0,a) = (2,[true,true]) := by
    induction n with
    | zero => exact .inl rfl
    | succ n ih =>
      rw [Cursor.run]
      rcases ih with h|h|h <;> rw [h]
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
      · exact .inl rfl
  rintro ⟨n,h⟩
  rcases inv n with e|e|e <;> rw [e] at h <;> contradiction
theorem stopA : stops A (0,b) := ⟨5,rfl⟩
theorem stopB : stops B (0,c) := ⟨4,rfl⟩
theorem liveB : ¬ stops B (0,d) := by
  have inv (n : Nat) : Cursor.run B n (0,d) ∈ ([(0,d),(1,[true,false,false]),
      (0,[false,false,false,true]),(1,[false,false,true]),(0,[false,true]),(1,[true])] : List State) := by
    induction n with
    | zero => exact .head _
    | succ n ih =>
      rw [Cursor.run]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ih
      rcases ih with e|e|e|e|e|e <;> rw [e] <;> decide
  rintro ⟨n,h⟩
  have t := inv n
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with e|e|e|e|e|e <;> rw [e] at h <;> contradiction
def orbit76 (v : Word) := v.tail ++ [!(v.getLast?.getD false)]
theorem merge76 : Cursor.run orbit76 3 c = Cursor.run orbit76 3 d := rfl
theorem equalDecisions (w : Word) : Rank.outcome c w = Rank.outcome d w := rfl
theorem noDecision (w : Word) (accept : List Term → Prop) :
    ¬ ∀ x, accept (Rank.outcome x w) ↔ stops B (0,x) := by
  intro h
  exact liveB ((h d).mp (by rw [← equalDecisions]; exact (h c).mpr stopB))
abbrev Sp := Term × List Term
def target (pre : List Term) (s : Sp) : Prop := s.1 = S ∧ ∃ tail, s.2 = pre ++ tail
def hits (pre : List Term) (s : Sp) := ∃ n v, run n s = some v ∧ target pre v
structure Simulation (f : State → State) (pre : List Term) where
  repr : State → Sp → Prop
  halt : ∀ i s, repr (i,[]) s → hits pre s
  step : ∀ i bit r s, repr (i,bit::r) s →
    ∃ k y, 0 < k ∧ run k s = some y ∧ repr (f (i,bit::r)) y ∧
      ∀ j v, j < k → run j s = some v → ¬ target pre v
variable {f : State → State} {pre : List Term}
theorem tailRun (n : Nat) (x : State) : Cursor.run f (n+1) x = Cursor.run f n (f x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih
theorem exactHit (m : Simulation f pre) {x s} (h : m.repr x s) : hits pre s ↔ stops f x := by
  constructor
  · rintro ⟨n,v,e,t⟩
    induction n using Nat.strongRecOn generalizing x s with
    | ind n ih =>
      rcases x with ⟨i,_|⟨bit,r⟩⟩
      · exact ⟨0,rfl⟩
      obtain ⟨k,y,pos,g,j,safe⟩ := m.step i bit r s h
      by_cases lt : n < k
      · exact False.elim (safe n v lt e t)
      rw [← Nat.add_sub_of_le (Nat.le_of_not_gt lt),seq,g] at e
      obtain ⟨a,u⟩ := ih (n-k) (by omega) j e
      exact ⟨a+1,by rw [tailRun]; exact u⟩
  · rintro ⟨n,e⟩
    induction n generalizing x s with
    | zero =>
      rcases x with ⟨i,w⟩
      change w = [] at e
      subst w
      exact m.halt i s h
    | succ n ih =>
      rcases x with ⟨i,_|⟨bit,r⟩⟩
      · exact m.halt i s h
      obtain ⟨k,y,_,g,j,_⟩ := m.step i bit r s h
      rw [tailRun] at e
      obtain ⟨a,v,u,t⟩ := ih j e
      exact ⟨k+a,v,by rw [seq,g]; exact u,t⟩
#print axioms exactHit
#print axioms noDecision
end Strict
