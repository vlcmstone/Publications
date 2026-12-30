import RelayOrdered

/- Insert the real answers of any larger finite request. A request
   below a terminal adds nothing and requires no simulated step. -/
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
open Ladder (Add Series)
open Canopy (Shape)
open Forest (has)
variable {l r : Shape} {V U T : View n} {J K : List Bits}

def masked (M : ROM.Machine n) (c : Tape.Cfg n) (P : Mask) : View n :=
  fun s => bif P s then Forest.source M s c else none

theorem Schedule.trans (h : Schedule M V J U) (d : Schedule M U K T) :
    Schedule M V (J++K) T := by
  induction h with
  | endAt => exact d
  | add g k _ ih => exact .add g k (ih d)

theorem prior (d : Add s l r) :
    s=[] ∨ ∃ t i, s=t++[i] ∧ has l t=true := by
  induction d with
  | root => exact .inl rfl
  | left _ _ ih =>
    rcases ih with g|⟨t,i,g,e⟩
    · subst_vars;exact .inr ⟨[],false,rfl,rfl⟩
    · subst_vars;exact .inr ⟨false::t,i,rfl,e⟩
  | right _ _ ih =>
    rcases ih with g|⟨t,i,g,e⟩
    · subst_vars;exact .inr ⟨[],true,rfl,rfl⟩
    · subst_vars;exact .inr ⟨true::t,i,rfl,e⟩

theorem origin (d : Forest.source M (s++[i]) c=some e) :
    ∃ b, Forest.source M s c=some (b,none) := by
  induction s generalizing c with
  | nil => exact ⟨_,rfl⟩
  | cons j s ih =>
    rw [List.cons_append,Forest.source.eq_def] at d
    rw [Forest.source.eq_def]
    dsimp only at d ⊢
    cases f : M j c.q c.a with
    | none =>
      rw [f] at d
      cases s <;> contradiction
    | some a =>
      obtain ⟨b,w,k⟩ := a
      rw [f] at d
      exact ih d

theorem singleMask (M : ROM.Machine n) (c : Tape.Cfg n) (d : Add s l r)
    (w : has l []=true) : ∃ J, Schedule M (masked M c (has l)) J (masked M c (has r)) := by
  rcases prior d with g|⟨t,i,rfl,a⟩
  · subst s;rw [d.new.1] at w;contradiction
  cases b : Forest.source M (t++[i]) c with
  | none =>
    have eq : masked M c (has r)=masked M c (has l) := by
      funext x
      by_cases e : x=t++[i]
      · subst x;simp [masked,b]
      · simp only [masked,d.only x e]
    rw [eq];exact ⟨_,.endAt _⟩
  | some e =>
    obtain ⟨k,g⟩ := origin b
    have q := Report.child g i
    have eq : masked M c (has r)=insert (masked M c (has l)) (t++[i]) (action M i k) := by
      funext x
      by_cases h : x=t++[i]
      · subst x;simp [masked,q,d.new.2,insert]
      · simp [masked,d.only x h,insert,h]
    rw [eq]
    exact ⟨_,.add (by simp [masked,a,g]) (by simp [masked,d.new.1]) (.endAt _)⟩

theorem scheduleMask (M : ROM.Machine n) (c : Tape.Cfg n) (d : Series l r)
    (w : has l []=true) : has r []=true ∧
      ∃ J, Schedule M (masked M c (has l)) J (masked M c (has r)) := by
  induction d with
  | stay => exact ⟨w,_,.endAt _⟩
  | @step a b s h =>
    refine ⟨?_,singleMask M c h w⟩
    by_cases g : []=s
    · rw [g];exact h.new.2
    · rw [h.only [] g];exact w
  | join _ _ i j =>
    obtain ⟨a,_,d⟩ := i w
    obtain ⟨f,_,q⟩ := j a
    exact ⟨f,_,d.trans q⟩

theorem current (h : Path (seed v p M w) x) :
    masked M (Contract.input p w) (domain n x)=W n x := by
  funext t
  cases d : W n x t with
  | none => simp [masked,domain,d]
  | some e => simp [masked,domain,d,(sound h d).1]

theorem larger (h : Path (seed v p M w) x) (q : Request P) (k : Includes (domain n x) P) :
    ∃ J z, Ordered n x J z ∧ Path x z ∧
      W n z=masked M (Contract.input p w) P ∧ observe n z=W n z := by
  obtain ⟨l,r,g⟩ := Forest.shapes (finite h).1
  obtain ⟨a,b,t⟩ := Forest.shapes q
  rw [← g,← t] at k
  obtain ⟨_,J,d⟩ := scheduleMask M (Contract.input p w)
    (Ladder.interpolate (Forest.inclusion k)) rfl
  rw [g,t,current h] at d
  obtain ⟨z,f,j,r⟩ := ordered h d
  exact ⟨J,z,f,f.path,j,r.trans j.symm⟩

#print axioms Relay.Focus.prior
#print axioms Relay.Focus.origin
#print axioms Relay.Focus.singleMask
#print axioms Relay.Focus.scheduleMask
#print axioms Relay.Focus.current
#print axioms Relay.Focus.larger
end Relay.Focus
