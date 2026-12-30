import Routes
namespace Routes60
open Head45 Head45.Term Return47 Dir
set_option maxHeartbeats 5000000
abbrev Bits := List Bool
def a0 := op A []
def b0 := op B []
def g0 := op C []
def word (b : Bool) := if b then [b0,g0,b0,b0] else [g0,b0,b0,b0]
def probe (b : Bool) := if b then [g0,a0,a0] else [a0,g0,a0]
def emit (b : Bool) := op B (word b)
def sendBit (b : Bool) := op A [a0,a0,a0,a0,emit b]
variable {u p q : Term} {l r : Wd}
theorem la (a : At u p q A (a0::l) r) : At u p q A l r := left (w:=[]) a
theorem lb (a : At u p q A (b0::l) r) : At u p q B l r := left (w:=[]) a
theorem lg (a : At u p q A (g0::l) r) : At u p q C l r := left (w:=[]) a
theorem ra (a : At u p q B l (a0::r)) : At u p q A l r := rightStep (w:=[]) a
theorem rb (a : At u p q B l (b0::r)) : At u p q B l r := rightStep (w:=[]) a
theorem rg (a : At u p q B l (g0::r)) : At u p q C l r := rightStep (w:=[]) a
theorem ca (a : At u p q C l (a0::r)) : At u p q A l (a0::r) := retain (w:=[]) a
theorem cb (a : At u p q C l (b0::r)) : At u p q B l (b0::r) := retain (w:=[]) a
theorem read (b : Bool) (a : At u p q B l (emit b::r)) :
    At u p q B (word b ++ l) r := by
  have j := rightStep (w:=word b) (i:=B) a
  cases b
  · exact rb (rb (rb (cb (rg j))))
  · exact rb (rb (cb (rg (rb j))))
theorem write (b : Bool) (a : At u p q A (sendBit b::l) r) :
    At u p q A l (emit b::r) := by
  have f := left (w:=[a0,a0,a0,a0,emit b]) (i:=A) a
  have h := left (i:=B) (w:=word b) (la (la (la (la f))))
  cases b
  · exact ra (lb (ra (lb (ra (lb (ca (lg (ra (rb (rb (rb (cb (rg h)))))))))))))
  · exact ra (lb (ra (lb (ca (lg (ra (lb (ra (rb (rb (cb (rg (rb h)))))))))))))
theorem matchBit (b : Bool) (a : At u p q A (word b ++ l) (probe b ++ r)) :
    At u p q A l r := by
  cases b
  · exact ra (lb (ca (rg (lb (ra (lb (ca (lg a))))))))
  · exact ra (lb (ra (lb (ca (lg (ca (rg (lb a))))))))
def Stuck (u p q : Term) := ∃ l r, At u p q C l (g0::r)
theorem mismatch (b : Bool) (a : At u p q A (word b ++ l) (probe (!b) ++ r)) :
    Stuck u p q := by
  cases b
  · exact ⟨_,_,lg a⟩
  · exact ⟨_,_,lg (ra (lb a))⟩
theorem outbound (w : Bits) (a : At u p q A (w.map sendBit ++ l) r) :
    At u p q A l (w.reverse.map emit ++ r) := by
  induction w generalizing r with
  | nil => exact a
  | cons b w ih =>
    simpa [List.reverse_cons] using ih (write b a)
theorem inbound (w : Bits) (a : At u p q B l (w.map emit ++ r)) :
    At u p q B (w.reverse.flatMap word ++ l) r := by
  induction w generalizing l with
  | nil => exact a
  | cons b w ih =>
    simpa [List.reverse_cons,List.append_assoc] using ih (read b a)
theorem transfer (w : Bits)
    (a : At u p q A (w.map sendBit ++ b0::l) (a0::r)) :
    At u p q A (w.flatMap word ++ l) r := by
  have g := inbound w.reverse (lb (outbound w a))
  rw [List.reverse_reverse] at g
  exact ra g
theorem agree (w : Bits)
    (a : At u p q A (w.flatMap word ++ l) (w.flatMap probe ++ r)) :
    At u p q A l r := by
  induction w with
  | nil => exact a
  | cons b w ih =>
    simp only [List.flatMap_cons,List.append_assoc] at a
    exact ih (matchBit b a)
def frame : Bits → Bits
 | [] => [true]
 | b::w => false::b::frame w
theorem disagree (w z : Bits) (ne : w ≠ z)
    (a : At u p q A ((frame w).flatMap word ++ l) ((frame z).flatMap probe ++ r)) :
    Stuck u p q := by
  induction w generalizing z with
  | nil =>
    cases z with
    | nil => contradiction
    | cons b z =>
      simp only [frame,List.flatMap_cons,List.append_assoc] at a
      exact mismatch true a
  | cons b w ih =>
    cases z with
    | nil =>
      simp only [frame,List.flatMap_cons,List.append_assoc] at a
      exact mismatch false a
    | cons c z =>
      simp only [frame,List.flatMap_cons,List.append_assoc] at a
      have j := matchBit false a
      by_cases h : c = b
      · subst c
        exact ih z (fun e => ne (by rw [e])) (matchBit b j)
      · have d0 : c = !b := by cases b <;> cases c <;> simp_all
        rw [d0] at j
        exact mismatch b j
def pairSeed (p q : Term) (w z : Bits) :=
  seed p q ((frame w).map sendBit ++ [b0]) (a0::(frame z).flatMap probe)
theorem test (p q : Term) (w z : Bits) :
    let x := pairSeed p q w z
    (w = z → ∃ y, Go x p (t y) ∧ Via y q) ∧ (w ≠ z → Stuck x p q) := by
  have h : At (pairSeed p q w z) p q A ((frame w).flatMap word ++ [])
      ((frame z).flatMap probe ++ []) := by
    rw [List.append_nil ((frame z).flatMap probe)]
    exact transfer _ (start _ _ _ _)
  constructor
  · intro j
    subst z
    obtain ⟨y,g,b,c⟩ := agree (frame w) h
    exact ⟨y,g.thenGo (b y),c⟩
  · intro j
    exact disagree w z j h
#print axioms transfer
#print axioms test
end Routes60
