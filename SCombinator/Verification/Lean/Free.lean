import LogFinal
namespace Free
open Bare Bare.Tree LeftmostH Contract
set_option maxHeartbeats 3000000
variable {a b c d : Tree}
inductive Path : Tree → Tree → Prop where
 | nil (x) : Path x x
 | more {x y z} : Step x y → Path y z → Path x z
theorem Path.trans (p : Path a b) (q : Path b c) : Path a c := by
 induction p with
 | nil => exact q
 | more h _ ih => exact .more h (ih q)
theorem Path.pair (p : Path a b) (q : Path c d) : Path (app a c) (app b d) := by
 induction p with
 | nil =>
   induction q with
   | nil => exact .nil _
   | more h _ ih => exact .more (.right _ h) ih
 | more h _ ih => exact .more (.left _ h) ih
inductive Rel : List Tree → List Tree → Prop where
 | nil : Rel [] []
 | cons {x y r s} : Path x y → Rel r s → Rel (x::r) (y::s)
theorem under {r s} (p : Path a b) (q : Rel r s) : Path (chain a r) (chain b s) := by
 induction q generalizing a b with
 | nil => exact p
 | cons h _ ih => exact ih (p.pair h)
theorem same (r : List Tree) : Rel r r := by
 induction r with
 | nil => exact .nil
 | cons _ _ ih => exact .cons (.nil _) ih
theorem preArgs (t : Tree) {r s} (h : Rel r s) : Rel (args t r) (args t s) := by
 induction t generalizing r s with
 | S => exact h
 | app x y ih _ => exact ih (.cons (.nil _) h)

theorem splitStep (e : Step a b) (r : List Tree) :
 H (chain a r) = some (chain b r) ∨ Rel (args a r) (args b r) := by
 induction e generalizing r with
 | here => left; rw [H,argsChain,List.append_nil]; rfl
 | left _ _ ih => exact ih (_::r)
 | right _ h _ => exact .inr (preArgs _ (.cons (.more h (.nil _)) (same r)))
theorem commute (p : Rel (args a []) (args b [])) (e : H b = some c) :
 ∃ d, H a = some d ∧ Path d c := by
 unfold H at *
 generalize args a [] = r at *
 generalize args b [] = s at *
 cases p with
 | nil => contradiction
 | cons f p =>
   cases p with
   | nil => contradiction
   | cons g p =>
     cases p with
     | nil => contradiction
     | cons x q =>
       cases e
       exact ⟨_,rfl,under ((f.pair x).pair (g.pair x)) q⟩
theorem reflex (p : Path a b) (e : b = S) : a = S := by
 induction p with
 | nil => exact e
 | more h _ ih => specialize ih e; cases h <;> contradiction
theorem reflects (p : Rel (args a []) (args b [])) (e : D b = .yes) : D a = .yes := by
 obtain ⟨r,rfl⟩ := (yes _).mp e
 rw [argsChain] at p
 have eq : chain S (args a []) = a := build a []
 generalize args a [] = l at p eq
 simp only [args] at p
 cases p with
 | cons h p =>
   cases p with
   | cons g p =>
     cases p with
     | cons x q =>
       rw [reflex h rfl,reflex g rfl,reflex x rfl] at eq
       exact (yes _).mpr ⟨_,eq.symm⟩
theorem factor (p : Path a b) (e : D b = .yes) :
 D a = .yes ∨ ∃ c, H a = some c ∧ Path c b := by
 induction p with
 | nil => exact .inl e
 | more h p ih =>
   rcases splitStep h [] with f|r
   · exact .inr ⟨_,f,p⟩
   rcases ih e with v|⟨c,g,t⟩
   · exact .inl (reflects r v)
   obtain ⟨d,k,u⟩ := commute r g
   exact .inr ⟨_,k,u.trans t⟩
open SizeH
def weight : Tree → Nat
 | S => 0
 | app x y => weight x + weight y + nodes x
theorem grows (e : Step a b) : nodes a ≤ nodes b ∧ (nodes a = nodes b → weight b < weight a) := by
 induction e with
 | here f g x =>
   cases x with
   | S => simp only [nodes,weight]; omega
   | app l r =>
     have v : nodes l > 0 := by cases l <;> simp [nodes]
     simp only [nodes,weight]; omega
 | left | right => simp only [nodes,weight]; omega
theorem le (p : Path a b) : nodes a ≤ nodes b := by
 induction p with
 | nil => exact Nat.le_refl _
 | more h _ ih => exact Nat.le_trans (grows h).1 ih
theorem headStep (h : H a = some b) : Step a b := by
 by_cases g : ar a < 3
 · rw [(inactive a g).1] at h; contradiction
 obtain ⟨y,e,f⟩ := active a (by omega)
 rw [h] at e; cases e; exact LeftmostH.sound f
theorem shift (e : H a = some b) (i : Nat) : orbit a (i+1) = orbit b i := by
 induction i with
 | zero => exact e
 | succ _ ih => rw [orbit,ih]; rfl
theorem reach {a b : Tree} (p : Path a b) (e : D b = .yes) :
 ∃ i y, orbit a i = some y ∧ D y = .yes := by
 rcases factor p e with d|⟨c,f,g⟩
 · exact ⟨0,_,rfl,d⟩
 have gt := grows (headStep f)
 have ls := le g
 obtain ⟨i,y,h,u⟩ := reach g e
 exact ⟨i+1,y,by rw [shift f]; exact h,u⟩
termination_by (nodes b - nodes a, weight a)
decreasing_by
 by_cases t : nodes a = nodes c
 · have u := gt.2 t
   rw [t]
   exact Prod.Lex.right _ u
 · apply Prod.Lex.left; omega

theorem path {i : Nat} (e : orbit a i = some b) : Path a b := by
 induction i generalizing b with
 | zero => simp [orbit] at e; subst b; exact .nil _
 | succ i ih =>
   rw [orbit] at e
   cases h : orbit a i with
   | none => rw [h] at e; contradiction
   | some t =>
     rw [h] at e
     exact (ih h).trans (.more (headStep e) (.nil _))
theorem arbitrary (a : Tree) :
 (∃ b, Path a b ∧ D b = .yes) ↔ ∃ i y, orbit a i = some y ∧ D y = .yes := by
 constructor
 · rintro ⟨_,p,e⟩; exact reach p e
 · rintro ⟨_,_,p,e⟩; exact ⟨_,path p,e⟩
theorem multiway {n : Nat} (T : Tape.TM n) (p : Fin n) (x : List Bool) :
 Tape.stops T (input p x) ↔ ∃ b, Path (Loader.E T p x) b ∧ D b = .yes := by
 rw [arbitrary]; exact (SharpH.both T p x).2.1
#print axioms multiway
end Free
