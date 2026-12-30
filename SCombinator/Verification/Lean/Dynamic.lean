import Active
namespace Dynamic
open Head45 Head45.Term Return47 Routes60 Reflection Multi Active Phase
set_option maxHeartbeats 6000000
variable {p i j : Nat} {a : Nat → Bits} {f : Nat → Nat}
def add (p : Nat) (a : Nat → Bits) (s : State) (v : Bits) : State :=
  (next p s.1 v.length,s.2 ++ labels p a s.1 v)
def finish (p : Nat) (a : Nat → Bits) (f : Nat → Nat) (s : State) :=
  Branch.Plan.stop (if decideQueue p a f s then 1 else 0)
def tree (p : Nat) (a : Nat → Bits) (f : Nat → Nat) : Nat → State → Bits → Branch.Plan
 | _,s,[] => finish p a f s
 | i,s,b::w =>
   if (a i).isEmpty then tree p a f ((i+1)%p) s w
   else .compare [b] [true] (tree p a f ((i+1)%p) (add p a s (a i)) w)
     (tree p a f ((i+1)%p) s w)
theorem assoc (hj : j<p) (a : Nat → Bits) (l : List Nat) (v w : Bits) :
    add p a (j,l) (v++w) = add p a (add p a (j,l) v) w := by
  simp only [add,List.length_append,concat hj,List.append_assoc,next,Nat.mod_add_mod,Nat.add_assoc]
theorem skip (hj : j<p) (a : Nat → Bits) (l : List Nat) :
    add p a (j,l) [] = (j,l) := by simp [add,next,labels,Nat.mod_eq_of_lt hj]
theorem trace (hj : j<p) (a : Nat → Bits) (f : Nat → Nat) (i : Nat) (w : Bits) (l : List Nat) :
    Branch.eval (tree p a f i (j,l) w) =
    Branch.eval (finish p a f (add p a (j,l) (out p a i w))) := by
  induction w generalizing i j l with
  | nil => rw [tree,out,skip hj]
  | cons b w ih =>
    rw [tree,out]
    split <;> rename_i h
    · have e := List.isEmpty_iff.mp h
      cases b <;> simpa [e] using ih hj ((i+1)%p) l
    · cases b with
      | false => simpa [Branch.eval] using ih hj ((i+1)%p) l
      | true =>
        simp only [Branch.eval,↓reduceIte,assoc hj]
        exact ih (Nat.mod_lt _ (by omega)) _ _
def plan (p : Nat) (a : Nat → Bits) (f : Nat → Nat) (i : Nat) (w : Bits) :=
  tree p a f i (next p i w.length,[]) w
def seedD (p : Nat) (a : Nat → Bits) (f : Nat → Nat) (i : Nat) (w : Bits) :=
  Branch.compile (plan p a f i w)
theorem closed (p : Nat) (a : Nat → Bits) (f : Nat → Nat) (i : Nat) (w : Bits) :
    Indexed.pure (seedD p a f i w) = true := Branch.purePlan _
theorem output (b : Budget p a f) (hi : i<p) (w : Bits) (r : W) :
    Hit Serial (target 1) (plug (seedD p a f i w) r) ↔ Strict.stops (Strict.source a p) (i,w) := by
  have hj : next p i w.length < p := Nat.mod_lt _ (by omega)
  rw [seedD,Branch.output,plan,trace hj,passStop hi,← correct b hj]
  change mark 1 = mark (if decideQueue p a f (encode p a (next p i w.length) (out p a i w)) then 1 else 0) ↔ _
  cases decideQueue p a f (encode p a (next p i w.length) (out p a i w)) <;> simp [mark]
def table (i : Nat) : Bits := if i=0 then [true] else if i=1 then [] else [false,true]
def unit (_ : Nat) := 1
theorem cert : Budget 3 table unit := by
  constructor
  · intro i _; exact Nat.zero_lt_succ _
  · intro h j u v
    have r : h=0 ∨ h=1 ∨ h=2 := by omega
    have t : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases r with r|r|r <;> rcases t with t|t|t <;> subst h <;> subst j <;> decide
theorem allA (w : Bits) (r : W) :
    Hit Serial (target 1) (plug (seedD 3 table unit 0 w) r) ↔ Strict.stops Strict.A (0,w) :=
  output cert (by decide) w r
#print axioms closed
#print axioms output
#print axioms allA
end Dynamic
