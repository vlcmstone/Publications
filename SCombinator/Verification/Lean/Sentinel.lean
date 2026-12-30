import Init

/- A code independent of the simulator. The sentinel is the most significant
   bit. In ordinary big-endian notation the digits are exactly 1 followed by w. -/
namespace Sentinel
abbrev Bits := List Bool
abbrev State := Nat × Bits
def push (b : Bool) (n : Nat) := 2*n + (bif b then 1 else 0)
def low (w : Bits) := w.foldr push 1
def encode (w : Bits) := low w.reverse
def peel (s : State) : State :=
  if s.1 ≤ 1 then s else (s.1/2, (s.1%2 == 1)::s.2)
def repeatStep : Nat → State → State
  | 0,s => s
  | i+1,s => peel (repeatStep i s)
def read (n : Nat) := (repeatStep n.log2 (n,[])).2
def slow (n : Nat) := (repeatStep n (n,[])).2
def decode (n : Nat) := if n=0 then none else some (read n)

theorem pos (s : Bits) : 0 < low s := by
  induction s with
  | nil => exact Nat.zero_lt_succ _
  | cons b s ih =>
    change 0<push b (low s)
    unfold push
    omega
theorem trim (b : Bool) (s : Bits) :
    2 ≤ low (b::s) ∧ low (b::s) / 2 = low s ∧ (low (b::s)%2 == 1) = b := by
  change 2 ≤ push b (low s) ∧ push b (low s) / 2 = low s ∧ (push b (low s)%2 == 1) = b
  have := pos s
  cases b <;> simp [push] <;> omega
theorem digits (s : Bits) : (low s).log2 = s.length := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    obtain ⟨a,h,_⟩ := trim b s
    rw [Nat.log2_def,ite_eq_left a,h,ih,List.length_cons]
theorem linear (w : Bits) : (encode w).log2+1 = w.length+1 := by
  rw [encode,digits,List.length_reverse]
theorem first (i : Nat) (s : State) :
    repeatStep (i+1) s = repeatStep i (peel s) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [repeatStep,ih,repeatStep]
theorem unwind (s w : Bits) :
    repeatStep s.length (low s,w) = (1,s.reverse++w) := by
  induction s generalizing w with
  | nil => rfl
  | cons b s ih =>
    obtain ⟨a,h,g⟩ := trim b s
    have d : peel (low (b::s),w) = (low s,b::w) := by
      simp only [peel,show ¬low (b::s)≤1 by omega,ite_false,h,g]
    rw [List.length_cons,first,d,ih,List.reverse_cons,List.append_assoc]; rfl

theorem inverse (w : Bits) : read (encode w) = w := by
  simp only [read,encode,digits,unwind,List.reverse_reverse,List.append_nil]
theorem checked (w : Bits) : decode (encode w) = some w := by
  have b : encode w ≠ 0 := Nat.ne_of_gt (pos _)
  rw [decode,ite_eq_right b,inverse]
theorem injective (v w : Bits) (h : encode v=encode w) : v=w := by
  rw [← inverse v,← inverse w,h]
theorem empty : encode [] = 1 ∧ decode 1=some [] ∧ decode 0=none := by
  exact ⟨rfl,checked [],rfl⟩
theorem append (w : Bits) (b : Bool) : encode (w++[b]) = push b (encode w) := by
  rw [encode,List.reverse_append]; rfl
theorem trailing (w : Bits) (m : Nat) :
    encode (w++List.replicate m false)=2^m*encode w ∧
    decode (encode (w++List.replicate m false))=some (w++List.replicate m false) := by
  refine ⟨?_,checked _⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ',← List.append_assoc,append,ih,Nat.pow_succ]
    simp [push,Nat.mul_assoc,Nat.mul_comm]

/-- Useful for a proof by primitive recursion on n. The fast reader only
    needs one iteration per digit of the original word. -/
theorem padded (s w : Bits) (k : Nat) :
    repeatStep (s.length+k) (low s,w) = (1,s.reverse++w) := by
  induction k with
  | zero => exact unwind _ _
  | succ k ih => rw [← Nat.add_assoc,repeatStep,ih]; rfl
theorem slowInverse (w : Bits) : slow (encode w) = w := by
  have a := Nat.log2_le_self (low w.reverse)
  rw [digits] at a
  have g := padded w.reverse [] (low w.reverse-w.reverse.length)
  rw [Nat.add_sub_of_le a] at g
  simp only [slow,encode,g,List.reverse_reverse,List.append_nil]

/-- A natural-number graph adapter. The inner graph can be absent, single-valued
    or many-valued. The statement includes exclusion of all stray outputs. -/
def lifted (F : Bits → Bits → Prop) (i j : Nat) :=
   ∃ w, F (slow i) w ∧ j = encode w
def words (io : Nat → Bits) (w : Bits) := io (encode w)
theorem transfer {F : Bits → Bits → Prop} {A : Nat → Bits → Prop} {io : Nat → Bits}
    (h : ∀ i out, A i out ↔ ∃ j, lifted F i j ∧ out=io j) (x out : Bits) :
    A (encode x) out ↔ ∃ w, F x w ∧ out=words io w := by
  rw [h]
  constructor
  · rintro ⟨_,⟨w,a,rfl⟩,e⟩
    rw [slowInverse] at a
    exact ⟨w,a,e⟩
  · rintro ⟨w,a,e⟩
    exact ⟨encode w,⟨w,by rwa [slowInverse],rfl⟩,e⟩
theorem naturals {F : Bits → Bits → Prop} {A : Nat → Nat → Prop}
    (h : ∀ i j, A i j ↔ lifted F i j) (x y : Bits) :
    A (encode x) (encode y) ↔ F x y := by
  rw [h,lifted,slowInverse]
  constructor
  · rintro ⟨z,a,e⟩
    exact (injective _ _ e).symm ▸ a
  · exact fun a => ⟨y,a,rfl⟩
theorem lengthIO {io : Nat → Bits}
    (h : ∀ k, 0<k → (io k).length=13*(k.log2+2)) (w : Bits) :
    (words io w).length=13*(w.length+2) := by
  rw [words,encode,h _ (pos _),digits,List.length_reverse]

#print axioms linear
#print axioms checked
#print axioms injective
#print axioms empty
#print axioms trailing
#print axioms slowInverse
#print axioms transfer
#print axioms naturals
#print axioms lengthIO
end Sentinel
