import RelayQuestion

/- One bit per initial state, parent state and address state. The
   after-move state is all that survives from the updated tape. -/
namespace Relay.Question
open Bare Bare.Tree
open Search (Bits)
open Look (Label scan arms spot terminal decode)
open Radius (inspect reader)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {n m : Nat} {p q z : Fin n} {d : Fin m} {c : Tape.Cfg n}
  {a b x y : Tree} {s : Bits} {ids : List Nat} {w i : Bool}

abbrev Cube (n m : Nat) := Fin n → Fin n → Fin m → Bool
def answers (Q : DFA n m) (x : Tree) (A : Cube n m) :=
  ∀ p (c : Tape.Cfg n) d, A p c.q d=true ↔ side Q p c d x
def kids (Q : DFA n m) (x : Tree) (A : Cube n m) :=
  ∀ p (c : Tape.Cfg n) d, A p c.q d=true ↔ below Q p c d x

def nothing (n m : Nat) : Cube n m := fun _ _ _ => false
def pair (Q : DFA n m) (A B : Cube n m) : Cube n m :=
  fun p q d => A p q (Q.next d false) || B p q (Q.next d true)

def answer (Q : DFA n m) (msg : List Nat) (cut on : Bool) (K : Cube n m) : Cube n m :=
  fun p q d =>
    if msg=[] then (!cut && on) && Q.test q d true
    else match decode p msg with
         | none => false
         | some (z,_,_) => Q.test z d false || K p z d

def root (Q : DFA n m) (p : Fin n) (K : Cube n m) : Bool :=
  Q.test p Q.start false || K p p Q.start

def code (n : Nat) (x : Tree) := (scan x).1.take (Trailer.width n+3)
def signal (x : Tree) := decide (Beacon.flag ∈ (args x []).drop 2)
def compiled (Q : DFA n m) (x : Tree) (K : Cube n m) : Cube n m :=
  answer Q (code n x) (scan x).2.isSome (signal x) K

variable {Q : DFA n m} {A B K : Cube n m}
theorem blank (h : arms (scan x).2=none) : kids Q x (nothing n m) := by
  intro p c d
  simp [nothing,below,h]

theorem join (h : arms (scan x).2=some (a,b)) (f : answers Q a A) (g : answers Q b B) :
    kids Q x (pair Q A B) := by
  intro p c d
  simp only [pair,Bool.or_eq_true,f _ c,g _ c]
  constructor
  · exact fun q => ⟨_,_,h,q⟩
  · rintro ⟨_,_,e,q⟩
    rw [h] at e;cases e;exact q

theorem codeEmpty (x : Tree) (n : Nat) : code n x=[] ↔ (scan x).1=[] := by
  unfold code
  cases (scan x).1 <;> simp

theorem cutOn (x : Tree) :
    (!(scan x).2.isSome && signal x)=true ↔ (scan x).2=none ∧ Beacon.flag ∈ (args x []).drop 2 := by
  cases (scan x).2 <;> simp [signal]

theorem movement (c : Tape.Cfg n) (z : Fin n) (w d : Bool) :
    (Tape.move c z w d).q=z := by cases d <;> rfl

theorem combine (g : kids Q (inspect x) K) :
    answers Q x (compiled Q (inspect x) K) := by
  intro p c d
  unfold compiled answer
  by_cases a : (scan (inspect x)).1=[]
  · rw [ite_eq_left ((codeEmpty _ _).mpr a),Bool.and_eq_true,cutOn]
    by_cases h : (scan (inspect x)).2=none ∧ Beacon.flag ∈ (args (inspect x) []).drop 2
    · have e : spot p c (inspect x)=some (.inl (Interfaces.stream (inspect x))) := by
        simp [spot,a,h]
      rw [stopped e,and_iff_right h]
    · have e : spot p c (inspect x)=none := by simp [spot,a,h]
      exact iff_of_false (fun k => h k.1) (absent e)
  · rw [ite_eq_right (mt (codeEmpty _ _).mp a)]
    unfold code
    rw [truncated]
    cases e : decode p (scan (inspect x)).1 with
    | none =>
      have u : spot p c (inspect x)=none := by simp [spot,a,e]
      exact iff_of_false Bool.false_ne_true (absent u)
    | some k =>
      obtain ⟨z,w,i⟩ := k
      have u : spot p c (inspect x)=some (.inr (Tape.move c z w i)) := by simp [spot,a,e]
      rw [running u,← g p (Tape.move c z w i) d,movement]
      exact Bool.or_eq_true_iff

theorem rootRead (h : kids Q x K) (j : c.q=p) :
    root Q p K=true ↔ found Q Q.start (fun s => reader p s c x) := by
  rw [split,← h p c Q.start,j]
  exact Bool.or_eq_true_iff

#print axioms Relay.Question.blank
#print axioms Relay.Question.join
#print axioms Relay.Question.codeEmpty
#print axioms Relay.Question.cutOn
#print axioms Relay.Question.combine
#print axioms Relay.Question.rootRead
end Relay.Question
