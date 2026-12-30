import RelayPrescribed

/- A schedule is specified on abstract labelled trees. It does not
   contain reduction paths, representatives or a choice of addresses by
   an evaluator. The ordered execution resolves even the silent intervals. -/
namespace Relay.Focus
open Bare Bare.Tree Free
open Blocks (Version)
open Search (Bits)
open Look (Label)
open Forest (seed observe Mask Request Includes)
open LeftmostH (Step)
open Report (action)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u w : Bits} {x y z a b : Tree} {i : Bool}
  {s r : Bits} {e : Label n} {P Q : Mask}

abbrev View (n : Nat) := Bits → Option (Label n)

def insert (V : View n) (s : Bits) (e : Label n) : View n :=
  fun t => if t=s then some e else V t

inductive Schedule (M : ROM.Machine n) : View n → List Bits → View n → Prop where
  | endAt (V : View n) : Schedule M V [] V
  | add {V U : View n} {s : Bits} {j : Bool} {c : Tape.Cfg n} {l : List Bits} :
      V s=some (c,none) → V (s++[j])=none →
      Schedule M (insert V (s++[j]) (action M j c)) l U →
      Schedule M V ((s++[j])::l) U

def Silent (n : Nat) (x y : Tree) :=
  Path x y ∧ ∀ t, Path x t → Path t y → W n t=W n x

inductive Ordered (n : Nat) : Tree → List Bits → Tree → Prop where
  | stop {x z : Tree} : Silent n x z → observe n z=W n z → Ordered n x [] z
  | next {x a b y z : Tree} {s : Bits} {l : List Bits} :
      Silent n x a → Step a b → Joint n s a b → W n a s=none →
      (∃ e, W n b s=some e) → Silent n b y → observe n y=W n y →
      Ordered n y l z → Ordered n x (s::l) z

variable {l : List Bits} {V : View n}
theorem Ordered.path (h : Ordered n x l y) : Path x y := by
  induction h with
  | stop a => exact a.1
  | next a b _ _ _ c _ _ ih => exact a.1.trans (.more b (c.1.trans ih))

theorem prescribedInsert (h : Path (seed v p M w) x) (q : W n x s=some (c,none))
    (k : W n x (s++[i])=none) :
    ∃ a b y, Silent n x a ∧ Step a b ∧ Joint n (s++[i]) a b ∧ W n a (s++[i])=none ∧
      W n b (s++[i])=some (action M i c) ∧ Silent n b y ∧ observe n y=W n y ∧
      W n y=insert (W n x) (s++[i]) (action M i c) := by
  obtain ⟨a,b,y,f,d,t,g,j,l,m,z,i',k'⟩ := prescribed h q k
  refine ⟨a,b,y,⟨f,i'⟩,d,l,by rw [g,k],m,
    ⟨t,fun _ e z => (k' _ e z).trans j.symm⟩,z,?_⟩
  funext r
  rw [← j,insert]
  split
  · subst r; exact m
  · rename_i e; rw [← l.2 _ e,g]

theorem ordered (h : Path (seed v p M w) x) (q : Schedule M (W n x) l V) :
    ∃ z, Ordered n x l z ∧ W n z=V ∧ observe n z=V := by
  generalize e : W n x=U at q
  induction q generalizing x with
  | endAt =>
    obtain ⟨y,d,g,b⟩ := fixedPath h
    exact ⟨y,.stop ⟨d,b⟩ (g.trans (b y d (.nil _)).symm),
      (b y d (.nil _)).trans e,g.trans e⟩
  | add d f _ ih =>
    rw [← e] at d f
    obtain ⟨a,b,y,g,q,m,o,j,k,z,u⟩ := prescribedInsert h d f
    rw [e] at u
    obtain ⟨_,i,l,r⟩ := ih (h.trans (g.1.trans (.more q k.1))) u
    exact ⟨_,.next g q m o ⟨_,j⟩ k z i,l,r⟩

#print axioms Relay.Focus.Ordered.path
#print axioms Relay.Focus.prescribedInsert
#print axioms Relay.Focus.ordered
end Relay.Focus
