import Position
namespace Ledger
open Head45 Head45.Term Return47 Routes60 Dir Indexed Reflection Multi
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
abbrev Word := List Bool
def enc : Bool → Term | false => b0 | true => pay 1
def code (w : Word) := w.map enc
-- Number of cells through the last L, including any initial debt.
def need : Word → Nat → Nat
 | [],_ => 0
 | true::w,k => need w (k+1)
 | false::w,k => k+1 + need w 0
def debt (k : Nat) := List.replicate k (loan 1)
def seed (w : Word) (m : Nat) := Routes60.seed (flag 1) (flag 0) (code w) (Indexed.os m)
def ans (w : Word) (m : Nat) := if need w 0 ≤ m then 1 else 0
variable {u : Term} {w : Word}
def answer (u : Term) (n m : Nat) := ∃ z, Go u (flag (if n ≤ m then 1 else 0)) z
theorem debit (w : Word) (h : ∀ m, At u (flag 1) (flag 0) A (code w) (Indexed.os m) →
    answer u (need w 0) m) (k m : Nat)
    (a : At u (flag 1) (flag 0) B (ls k ++ code w) (Indexed.os m)) :
    answer u (k+1+need w 0) m := by
  induction k generalizing m with
  | zero =>
    cases m with
    | zero =>
      obtain ⟨z,g,_,b⟩ := a
      unfold answer
      exact ⟨_,by rw [ite_eq_right (by omega)]; exact g.thenGo ((show Via z (flag 0) from b).rd z)⟩
    | succ m =>
      unfold answer
      simp only [show (0+1+need w 0 ≤ m+1) ↔ need w 0 ≤ m by omega]
      exact h m (ra a)
  | succ k ih =>
    cases m with
    | zero =>
      obtain ⟨z,g,_,b⟩ := a
      unfold answer
      exact ⟨_,by rw [ite_eq_right (by omega)]; exact g.thenGo ((show Via z (flag 0) from b).rd z)⟩
    | succ m =>
      unfold answer
      simp only [show (k+1+1+need w 0 ≤ m+1) ↔ k+1+need w 0 ≤ m by omega]
      exact ih m (lb (ra a))
theorem execute (w : Word) (k m : Nat)
    (a : At u (flag 1) (flag 0) A (code w) (debt k ++ Indexed.os m)) :
    answer u (need w k) m := by
  induction w generalizing k m with
  | nil =>
    obtain ⟨z,g,b,_⟩ := a
    unfold answer
    exact ⟨_,by rw [need,ite_eq_left (Nat.zero_le m)]; exact g.thenGo ((show Next z (flag 1) from b) z)⟩
  | cons i w ih =>
    cases i with
    | true => exact ih (k+1) m (payA 1 a)
    | false =>
      exact debit w (fun j => ih 0 j) k m (PosRun.rebuild k (lb a))
theorem run (w : Word) (m : Nat) : ∃ z, Go (seed w m) (flag (ans w m)) z :=
  execute w 0 m (start _ _ _ _)
theorem closed (w : Word) (m : Nat) : Indexed.pure (seed w m) = true := by
  have a : Indexed.pure (cells (code w) (flag 1)) = true := by
    induction w with
    | nil => decide
    | cons i w ih =>
      change Indexed.pure (cell (enc i) (cells (code w) (flag 1))) = true
      simp only [cell,t,Indexed.pure,ih]; cases i <;> decide
  have b : Indexed.pure (cells (Indexed.os m) (flag 0)) = true := by
    induction m with
    | zero => decide
    | succ m ih =>
      change Indexed.pure (cell a0 (cells (Indexed.os m) (flag 0))) = true
      simp only [cell,t,Indexed.pure,ih]; decide
  simp only [seed,Routes60.seed,plain,t,Indexed.pure,a,b]
  decide
theorem output (w : Word) (m : Nat) (r : W) (j : Nat) :
    Hit Serial (target j) (plug (seed w m) r) ↔ mark j = mark (ans w m) := by
  obtain ⟨z,⟨_,t⟩⟩ := run w m
  obtain ⟨tail,f⟩ := t r
  have a := sound f
  rw [treeSp,treeSp] at a
  have b : Hit Steps (target (ans w m)) (plug (seed w m) r) := ⟨z::tail,a⟩
  rw [serialHit (rigid j)]
  constructor
  · intro p
    exact unique ((reflectHit (rigid j)).mpr p) ((reflectHit (rigid _)).mpr b)
  · intro p
    unfold target at b ⊢
    rw [p]
    exact b
#print axioms output
theorem offset (w : Word) (k : Nat) :
    need w k = if need w 0 = 0 then 0 else k + need w 0 := by
  induction w generalizing k with
  | nil => simp [need]
  | cons i w ih =>
    cases i with
    | false => simp [need,Nat.add_assoc]
    | true =>
      simp only [need]
      by_cases e : need w 0 = 0 <;> simp [ih (k+1),ih 1,e,Nat.add_assoc]
theorem append (a b : Word) (k : Nat) : need (a++b) k =
    if need b 0 = 0 then need a k else k+a.length+need b 0 := by
  induction a generalizing k with
  | nil => simp [offset b k,need]
  | cons i a ih =>
    cases i <;> simp only [List.cons_append,List.length_cons,need,ih] <;> split <;> omega
def same (a b : Word) :=
  ∀ l r : Word, ∀ m j : Nat, ∀ tail : W,
    Hit Serial (target j) (plug (seed (l++a++r) m) tail) ↔
    Hit Serial (target j) (plug (seed (l++b++r) m) tail)
theorem threshold (w : Word) (m : Nat) :
    Hit Serial (target 1) (seed w m) ↔ need w 0 ≤ m := by
  have e := output w m [] 1
  by_cases h : need w 0 ≤ m <;> simpa [ans,mark,plug,h] using e
theorem identify {a b : Word} (h : same a b) (r : Word) :
    need (a++r) 0 = need (b++r) 0 := by
  have e (m : Nat) : need (a++r) 0 ≤ m ↔ need (b++r) 0 ≤ m := by
    rw [← threshold,← threshold]
    exact h [] r m 1 []
  exact Nat.le_antisymm ((e _).mpr (Nat.le_refl _)) ((e _).mp (Nat.le_refl _))
theorem classify (a b : Word) :
    same a b ↔ a.length = b.length ∧ need a 0 = need b 0 := by
  constructor
  · intro h
    have x := identify h []
    have y := identify h [false]
    simp [append,need] at y
    simp only [List.append_nil] at x
    exact ⟨by omega,x⟩
  · rintro ⟨e,f⟩ l r m j tail
    simp only [output,ans,append,List.length_append,e,f]
theorem collision (a b : Word) :
    same (a++b++(a++b)) (b++a++(a++b)) := by
  rw [classify]
  constructor
  · simp only [List.length_append]; omega
  · by_cases e : need a 0 = 0 <;> by_cases f : need b 0 = 0 <;> simp [append,e,f] <;> omega
theorem zeroMismatch : ¬ same [false,true] [false] := by
  rw [classify]
  decide
#print axioms closed
#print axioms classify
#print axioms collision
#print axioms zeroMismatch
end Ledger
namespace Compare
open Head45 Head45.Term Return47 Routes60 Multi Reflection
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
theorem escape (y z : Term) (r : W) : ¬ Locked (spine (cell g0 y) (e z::r)) := by
  intro h
  have a : Safe ((S ⬝ (S ⬝ g0)) :: t (S ⬝ y) :: e z :: r) := h.2
  cases a with
  | main b _ _ => exact (notSingle b).2 _ rfl
theorem forever {x y : Term} (v : Via x (cell g0 y)) (n : Nat) :
    ∃ z i, 25*n ≤ i ∧ Pre i (x ⬝ e x) (cell g0 y) (e z) := by
  induction n generalizing x with
  | zero =>
    obtain ⟨i,u⟩ := v.re x
    exact ⟨x,i,Nat.zero_le _,u⟩
  | succ n ih =>
    let m := view y (e x)
    have w : Via m x := ⟨fun _ => ⟨15,fun _ => ⟨_,rfl⟩⟩,
      fun _ => ⟨13,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩⟩
    obtain ⟨z,i,b,r⟩ := ih (w.chain v)
    obtain ⟨j,f⟩ := v.re x
    have g : Pre 25 (cell g0 y ⬝ e x) m (e m) := fun _ => ⟨_,rfl⟩
    exact ⟨z,j+25+i,by omega,Preserve.timed (Preserve.timed f g) r⟩
theorem negative {u p q : Term} (h : Stuck u p q) (r : W) (i : Nat) :
    ¬ Hit Serial (target i) (plug u r) := by
  rw [serialHit (rigid i),← reflectHit (rigid i)]
  apply exclude
  intro n
  obtain ⟨_,_,x,⟨j,b⟩,_,y,v,_⟩ := h
  obtain ⟨z,k,f,g⟩ := forever v (n+1)
  have c : Pre j u x (e x) := b
  obtain ⟨tail,d⟩ := Preserve.timed c g r
  rw [sp]
  exact ⟨j+k,_,by omega,d,escape y z tail⟩
def seed (w z : Bits) := pairSeed (flag 0) S w z
theorem output (w z : Bits) (r : W) : Hit Serial (target 0) (plug (seed w z) r) ↔ w = z := by
  obtain ⟨ok,bad⟩ := Routes60.test (flag 0) S w z
  constructor
  · intro h
    exact Classical.byContradiction (fun ne => negative (bad ne) r 0 h)
  · intro eq
    obtain ⟨y,⟨k,g⟩,_⟩ := ok eq
    obtain ⟨l,d⟩ := g r
    have e := sound d
    rw [treeSp,treeSp] at e
    rw [serialHit (rigid 0)]
    exact ⟨t y::l,e⟩
theorem closed (w z : Bits) : Indexed.pure (seed w z) = true := by
  have a (v : Bits) : Indexed.pure (cells (v.map sendBit ++ [b0]) (flag 0)) = true := by
    induction v with
    | nil => decide
    | cons b v ih =>
      simp only [List.map_cons,List.cons_append,cells,cell,t,Indexed.pure,ih]
      cases b <;> decide
  have b (v : Bits) : Indexed.pure (cells (v.flatMap Routes60.probe) S) = true := by
    induction v with
    | nil => decide
    | cons c v ih =>
      cases c <;> simp only [List.flatMap_cons,Routes60.probe,↓reduceIte,Bool.false_eq_true,
        List.cons_append,List.nil_append,cells,cell,t,Indexed.pure,ih] <;> decide
  simp only [seed,pairSeed,Routes60.seed,plain,t,cells,cell,Indexed.pure,a,b]
  decide
theorem separates (v w : Bits) :
    (∀ z, Hit Serial (target 0) (seed v z) ↔ Hit Serial (target 0) (seed w z)) ↔ v = w := by
  constructor
  · intro h
    exact (output v w []).mp ((h w).mpr ((output w w []).mpr rfl))
  · intro h; rw [h]; simp
#print axioms closed
#print axioms output
#print axioms separates
end Compare
