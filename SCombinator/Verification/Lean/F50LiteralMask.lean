import Init

/- A shift register for the two opposite probe patterns. Index 0 is
   always set. Index 16 is read BEFORE shifting for the present letter. -/
namespace Fixed50.LiteralMask
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev Tape := List Bool

def letters (p : Bool) : Nat :=
  if p then 0b1100110011100111 else 0b0011001100011000
def stem (p : Bool) : Nat → Tape
  | 0 => []
  | k+1 => stem p k ++ [(letters p).testBit k]
theorem spell :
    stem true 16 =
      [true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true] ∧
    stem false 16 = (stem true 16).map Bool.not := by decide

def mask (p b : Bool) := if b then letters p else letters (!p)
def push (p : Bool) (x : Nat) (b : Bool) := 1 ||| ((x &&& mask p b) <<< 1)
def fold (p : Bool) : Nat → Tape → Nat
  | x, [] => x
  | x, b::w => fold p (push p x b) w

variable {x y k : Nat} {p b : Bool} {v w : Tape}

theorem bitZero (p : Bool) (x : Nat) (b : Bool) :
    (push p x b).testBit 0=true := by
  rw [push,Nat.testBit_or,Nat.testBit_one_zero] <;> rfl

theorem bitNext (p : Bool) (x : Nat) (b : Bool) (k : Nat) :
    (push p x b).testBit (k+1)=true ↔ x.testBit k=true ∧ (mask p b).testBit k=true := by
  have g : k+1 ≥ 1 := by omega
  rw [push,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_true g,Bool.true_and,
    Nat.add_sub_cancel,Nat.testBit_and]
  have e : (1:Nat).testBit (k+1)=false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    omega
  rw [e,Bool.false_or,Bool.and_eq_true]

theorem expected (p b : Bool) (h : k<16) :
    (mask p b).testBit k=true ↔ (letters p).testBit k=b := by
  have check : ∀ i : Fin 16, ∀ s t : Bool,
      (mask s t).testBit i.val=true ↔ (letters s).testBit i.val=t := by decide
  exact check ⟨k,h⟩ p b

theorem together (p : Bool) (x : Nat) (v w : Tape) :
    fold p x (v++w) = fold p (fold p x v) w := by
  induction v generalizing x with
  | nil => rfl
  | cons b v ih => exact ih _

theorem starts (h : x.testBit 0=true) (p : Bool) (v : Tape) :
    (fold p x v).testBit 0=true := by
  induction v generalizing x with
  | nil => exact h
  | cons b v ih => exact ih (bitZero p x b)

theorem exactBit (p : Bool) (v : Tape) (h : k≤16) :
    (fold p 1 v).testBit k=true ↔ ∃ z, z ++ stem p k = v := by
  induction k generalizing v with
  | zero =>
    exact iff_of_true (starts Nat.testBit_one_zero p v) ⟨v,List.append_nil _⟩
  | succ k ih =>
    rw [stem]
    rcases List.eq_nil_or_concat v with rfl|⟨u,b,rfl⟩
    · simp [fold,Nat.testBit_one_eq_true_iff_self_eq_zero,← List.append_assoc] <;> omega
    · rw [List.concat_eq_append,together]
      change (push p (fold p 1 u) b).testBit (k+1)=true ↔ _
      rw [bitNext,expected p b (by omega),ih u (by omega)]
      simp only [← List.append_assoc,List.append_singleton_inj]
      exact ⟨fun ⟨⟨z,e⟩,d⟩ => ⟨z,e,d⟩,fun ⟨z,e,d⟩ => ⟨⟨z,e⟩,d⟩⟩

def Sub (x y : Nat) := ∀ i, x.testBit i=true → y.testBit i=true

theorem fromOr (e : x ||| y = y) : Sub x y := by
  intro i h
  have g := congrArg (fun z : Nat => z.testBit i) e
  change (x ||| y).testBit i=y.testBit i at g
  rw [Nat.testBit_or,h] at g
  exact g.symm

theorem first (h : x.testBit 0=true) : Sub 1 x := by
  intro i e
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at e
  subst i
  exact h

theorem pushMono (h : Sub x y) (p b : Bool) : Sub (push p x b) (push p y b) := by
  intro i e
  cases i with
  | zero => exact bitZero _ _ _
  | succ i =>
    obtain ⟨a,c⟩ := (bitNext _ _ _ _).mp e
    exact (bitNext _ _ _ _).mpr ⟨h i a,c⟩

theorem monotone (h : Sub x y) (p : Bool) (v : Tape) :
    Sub (fold p x v) (fold p y v) := by
  induction v generalizing x y with
  | nil => exact h
  | cons b v ih => exact ih (pushMono h p b)

def gate (p b : Bool) := if p=b then 2 else 3
def tag (p : Bool) (x : Nat) (b : Bool) :=
  if x.testBit 16 then gate p b else 0
def tokens (p : Bool) : Nat → Tape → List Nat
  | _, [] => []
  | x, b::v => tag p x b :: tokens p (push p x b) v

theorem splice (p : Bool) (x : Nat) (v w : Tape) :
    tokens p x (v++w) = tokens p x v ++ tokens p (fold p x v) w := by
  induction v generalizing x with
  | nil => rfl
  | cons b v ih => simp only [List.cons_append,tokens,fold,ih]

theorem window (p b : Bool) (v w : Tape) :
    tokens p 1 (v ++ b::w) =
      tokens p 1 v ++ (if stem p 16 <:+ v then gate p b else 0)
        :: tokens p (push p (fold p 1 v) b) w := by
  have e : (fold p 1 v).testBit 16=true ↔ stem p 16 <:+ v :=
    (exactBit p v (Nat.le_refl 16)).trans List.suffix_iff_exists_append_eq.symm
  simp only [splice,tokens,tag,e]

theorem squeeze {m : Nat} (a : Sub x m) (b : Sub m y) (p : Bool) (v : Tape)
    (e : tokens p x v=tokens p y v) : tokens p m v=tokens p y v := by
  induction v generalizing x m y with
  | nil => rfl
  | cons d v ih =>
    simp only [tokens,List.cons.injEq] at e ⊢
    refine ⟨?_,ih (pushMono a p d) (pushMono b p d) e.2⟩
    have eq := e.1
    have l := a 16
    have r := b 16
    unfold tag gate at eq ⊢
    cases ex : x.testBit 16 <;> cases em : m.testBit 16 <;> cases ey : y.testBit 16 <;>
      simp [ex,em,ey] at l r eq ⊢ <;> split at eq <;> contradiction

#print axioms Fixed50.LiteralMask.spell
#print axioms Fixed50.LiteralMask.bitZero
#print axioms Fixed50.LiteralMask.bitNext
#print axioms Fixed50.LiteralMask.expected
#print axioms Fixed50.LiteralMask.together
#print axioms Fixed50.LiteralMask.starts
#print axioms Fixed50.LiteralMask.exactBit
#print axioms Fixed50.LiteralMask.fromOr
#print axioms Fixed50.LiteralMask.first
#print axioms Fixed50.LiteralMask.pushMono
#print axioms Fixed50.LiteralMask.monotone
#print axioms Fixed50.LiteralMask.splice
#print axioms Fixed50.LiteralMask.window
#print axioms Fixed50.LiteralMask.squeeze
end Fixed50.LiteralMask
