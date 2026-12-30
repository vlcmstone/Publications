import Anchor
namespace Borrow
open Head45 Head45.Term Return47 Routes60 Dir Multi Reflection
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
abbrev Word := List Nat
def token : Nat → Term
 | 0 => g0
 | i+1 => op B [token i]
def lower : Nat → Word
 | 0 => []
 | i+1 => lower i ++ [i]
def tape (w : Word) := w.map token
def value : Word → Nat
 | [] => 0
 | i::l => 2^i + value l
def valid : Nat → Word → Prop
 | _,[] => True
 | k,i::l => k ≤ i ∧ valid (i+1) l
def carry (k : Nat) : Word → Word
 | [] => [k]
 | i::l => if i = k then carry (k+1) l else k::i::l
theorem cost (i : Nat) (l : Word) : value (lower i ++ l) + 1 = value (i::l) := by
  induction i generalizing l with
  | zero => simp [lower,value,Nat.add_comm]
  | succ i ih =>
    rw [lower,List.append_assoc,List.singleton_append,ih,value,value,value,Nat.pow_succ]
    omega
theorem inverse (i : Nat) (l : Word) (v : valid (i+1) l) :
    ∀ k j, k+j = i → carry k ((lower j).map (fun n => k+n) ++ l) = i::l := by
  intro k j
  induction j generalizing k with
  | zero =>
    intro h
    simp only [Nat.add_zero] at h
    subst k
    cases l with
    | nil => rfl
    | cons a r =>
      have lt := (show i+1 ≤ a ∧ valid (a+1) r from v).1
      simp [lower,carry,show a ≠ i by omega]
  | succ j ih =>
    intro h
    have e (b : Nat) : (lower (b+1)).map (fun n => k+n) =
        k :: (lower b).map (fun n => k+1+n) := by
      induction b with
      | zero => simp [lower]
      | succ b hb =>
        rw [lower,List.map_append,hb]
        conv => rhs; rw [lower,List.map_append]
        simp [Nat.add_assoc,Nat.add_comm 1 b]
    rw [e,List.cons_append,carry,ite_eq_left rfl]
    exact ih (k+1) (by omega)
theorem undo (i : Nat) (l : Word) (v : valid (i+1) l) :
    carry 0 (lower i ++ l) = i::l := by
  simpa using inverse i l v 0 i (Nat.zero_add _)
theorem canonical (i : Nat) (l : Word) (v : valid (i+1) l) :
    valid 0 (lower i ++ l) := by
  suffices ∀ j r, valid j r → valid 0 (lower j ++ r) from
    this i l (by cases l with
      | nil => trivial
      | cons a r =>
        rw [valid] at v ⊢
        exact ⟨by omega,v.2⟩)
  intro j
  induction j with
  | zero => exact fun _ h => h
  | succ j ih =>
    intro r h
    rw [lower,List.append_assoc,List.singleton_append]
    exact ih _ ⟨Nat.le_refl _,h⟩
variable {u p q x : Term} {l r : Wd}
theorem unwind (i : Nat) (a : At u p q B l (token i::r)) :
    At u p q C (tape (lower i) ++ l) r := by
  induction i generalizing l with
  | zero => exact rg a
  | succ i ih =>
    have b := rightStep (w:=[token i]) (i:=B) a
    simp only [lower,tape,List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append]
    exact ih b
theorem expand (i : Nat) (a : At u p q A (token i::l) r) :
    At u p q C (tape (lower i) ++ l) r := by
  cases i with
  | zero => exact lg a
  | succ i =>
    have b := left (w:=[token i]) (i:=B) a
    simp only [lower,tape,List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append]
    exact unwind i b
def Ready (p : Term) (w : Word) (x : Term) :=
  Left p (tape w) x ∧ Right S [a0] x
theorem turn {i : Nat} {w : Word} (a : Ready p (i::w) x) :
    ∃ z n, 3 ≤ n ∧ Pre n (x ⬝ t x) z (t z) ∧ Ready p (lower i ++ w) z := by
  obtain ⟨⟨y,h,f⟩,r⟩ := a
  let m := view y (t x)
  have c : Pre 3 (cell (token i) y ⬝ t x) (token i) m := fun _ => ⟨_,rfl⟩
  have b : At (token i ⬝ m) p S C (tape (lower i) ++ tape w) [a0] := by
    have d1 := passL (show Next m y from fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩) f
    have d2 := passR (viewVia y x) r
    have start : Go (token i ⬝ m) (token i) m := ⟨0,fun _ => ⟨_,rfl⟩⟩
    cases i with
    | zero => exact act (i:=C) (w:=[]) start d1 d2
    | succ i =>
      have j := act (i:=B) (w:=[token i]) start d1 d2
      simp only [lower,tape,List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append]
      exact unwind i j
  obtain ⟨z,⟨j,g⟩,l,d1⟩ := ca b
  obtain ⟨n,k⟩ := h x
  exact ⟨z,n+3+j,by omega,Preserve.timed (Preserve.timed k c) g,by simpa [tape] using l,d1⟩
theorem timed {w : Word} (a : Ready p w x) :
    ∃ z n, 3*value w ≤ n ∧ Pre n (x ⬝ t x) p (t z) ∧ Ready p [] z := by
  induction j : value w using Nat.strongRecOn generalizing w x with
  | ind j ih =>
    cases w with
    | nil =>
      obtain ⟨i,u⟩ := (show Next x p from a.1) x
      exact ⟨x,i,by simp [← j,value],u,a⟩
    | cons i w =>
      obtain ⟨z,n,hn,f,b⟩ := turn a
      have e := cost i w
      obtain ⟨y,k,hk,g,d1⟩ := ih (value (lower i ++ w)) (by omega) b rfl
      exact ⟨y,n+k,by omega,Preserve.timed f g,d1⟩
def seed (p : Term) (w : Word) := o ⬝ plain (cells (tape w) p) (cell a0 S)
theorem whole (p : Term) (w : Word) :
    ∃ z n, 3+3*value w ≤ n ∧ Pre n (seed p w) p (t z) ∧ Ready p [] z := by
  let y := plain (cells (tape w) p) (cell a0 S)
  have l := pushL (tape w) (show Left p [] p from fun _ => ⟨0,fun _ => ⟨_,rfl⟩⟩)
  rw [List.append_nil] at l
  have a : Ready p w y := ⟨passL (plainT _ _) l,_,plainVia _ _,ident _⟩
  obtain ⟨z,n,h,u,b⟩ := timed a
  have v : Pre 3 (seed p w) y (t y) := fun _ => ⟨_,rfl⟩
  exact ⟨z,3+n,by omega,Preserve.timed v u,b⟩
theorem closed (w : Word) (hp : Indexed.pure p = true) : Indexed.pure (seed p w) = true := by
  have h (i : Nat) : Indexed.pure (token i) = true := by
    induction i with
    | zero => decide
    | succ i ih => simp only [token,op,make,row,install,delta,Indexed.pure,ih]; decide
  have e : Indexed.pure (cells (tape w) p) = true := by
    induction w with
    | nil => exact hp
    | cons i w ih =>
      change Indexed.pure (cell (token i) (cells (tape w) p)) = true
      simp only [cell,delta,t,Indexed.pure,h,ih]
      decide
  simp only [seed,plain,t,Indexed.pure,e]
  decide
#print axioms turn
#print axioms whole
#print axioms closed
#print axioms undo
#print axioms canonical
open Cycle
theorem tokenSize (i : Nat) : size (token i) = 23 + 48*i := by
  induction i with
  | zero => decide
  | succ i ih =>
    simp only [token,op,make,row,install,delta,size,ih]
    have a : size (cmd B) = 23 := by decide
    omega
theorem linear (i : Nat) : size (seed (flag 0) [i]) = 107 + 48*i := by
  have a : size (flag 0) = 23 := by decide
  have b : size o = 11 := by decide
  have c : size a0 = 11 := by decide
  simp only [seed,plain,tape,List.map_cons,List.map_nil,cells,cell,delta,t,size,tokenSize]
  omega
theorem exponential (i : Nat) :
    ∃ z n, 3+3*2^i ≤ n ∧ Pre n (seed (flag 0) [i]) (flag 0) (t z) ∧ Ready (flag 0) [] z := by
  simpa [value] using whole (flag 0) [i]
#print axioms linear
#print axioms exponential
theorem first (i j m : Nat) (r l : W)
    (h : Head45.run m (spine (seed (flag 0) [i]) r) = some (spine (flag j) l)) :
    3+3*2^i ≤ m := by
  obtain ⟨z,n,b,u,_⟩ := exponential i
  obtain ⟨tail,e⟩ := u r
  by_cases a : n ≤ m
  · omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show m+1 ≤ n by omega)
  rw [hk,Nat.add_assoc,seq,h] at e
  change Head45.run (1+k) (spine (flag j) l) = _ at e
  rw [Nat.add_comm 1] at e
  cases l with
  | nil => simp [flag,spine,Head45.run] at e
  | cons y ys =>
    have f : Head45.run k (spine (Reflection.A ⬝ y ⬝ (mark j ⬝ y)) ys) =
        some (spine (flag 0) (t z :: tail)) := e
    have d := sound f
    rw [treeSp,treeSp] at d
    exact False.elim (noLater j 0 y ys ⟨t z::tail,d⟩)
#print axioms first
end Borrow

namespace Borrow
open Anchor Cycle Head45 Routes60
inductive Path : Anchor.State → Anchor.State → Prop
 | refl (a) : Path a a
 | more {a b c} : Step a b → Path b c → Path a c
theorem ceiling {a b : Anchor.State} (h : Path a b) {k : Nat}
    (e : total k a = 0) : total k b = 0 := by
  induction h with
  | refl => exact e
  | more s _ ih =>
    have l := (drop s (Nat.le_of_lt (top s e))).1
    exact ih (by omega)
theorem noCarry (l r : Wd) (n : Nat) (h : mass l + mass r < 23 + 48*n)
    (i j : Dir) (u v : Wd) :
    ¬ Path ⟨i,tape (lower n) ++ l,r⟩ ⟨j,token n :: u,v⟩ := by
  let k := 23 + 48*n
  have aux (m : Nat) (a : m ≤ n) : count k (tape (lower m)) = 0 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      unfold tape at *
      rw [lower,List.map_append,Anchor.add,ih (by omega)]
      simp only [List.map_cons,List.map_nil,count,tokenSize]
      rw [ite_eq_right (by unfold k; omega)]
  intro path
  have e : total k ⟨i,tape (lower n) ++ l,r⟩ = 0 := by
    unfold total
    rw [Anchor.add,aux n (by omega),empty k l (by unfold k; omega),empty k r (by unfold k; omega)]
  have g := ceiling path e
  change count k (token n::u) + count k v = 0 at g
  rw [count,tokenSize,ite_eq_left (Nat.le_refl k)] at g
  omega
#print axioms noCarry
end Borrow
