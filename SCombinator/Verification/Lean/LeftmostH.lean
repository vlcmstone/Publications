import Size
namespace LeftmostH
open Bare Bare.Tree
def root : Tree → Option Tree
 | app (app (app S f) g) x => some (app (app f x) (app g x))
 | _ => none
def L : Tree → Option Tree
 | S => none
 | app a b =>
   match root (app a b) with
   | some t => some t
   | none =>
     match L a with
     | some u => some (app u b)
     | none => (L b).map (app a)
def iter (x : Tree) : Nat → Option Tree
 | 0 => some x
 | i+1 => (iter x i).bind L
def ar : Tree → Nat
 | S => 0
 | app f _ => ar f + 1
inductive Step : Tree → Tree → Prop where
 | here (f g x) : Step (app (app (app S f) g) x) (app (app f x) (app g x))
 | left {a c} (b) : Step a c → Step (app a b) (app c b)
 | right {b c} (a) : Step b c → Step (app a b) (app a c)
theorem deficient {a b} (e : Step a b) (h : ar a < 3) : ar b = ar a := by
 induction e with
 | here => simp [ar] at h
 | left _ _ ih => simp only [ar] at h ⊢; rw [ih (by omega)]
 | right => rfl
theorem rootStep {a b} (g : root a = some b) : Step a b := by
 unfold root at g
 split at g
 · cases g; exact .here _ _ _
 · contradiction
theorem sound {a b} (e : L a = some b) : Step a b := by
 induction a generalizing b with
 | S => contradiction
 | app a x ih jh =>
   rw [L] at e
   split at e
   · rename_i u g
     cases e
     exact rootStep g
   · split at e
     · rename_i u g
       cases e
       exact .left _ (ih g)
     · cases q : L x with
       | none => rw [q] at e; contradiction
       | some z => rw [q] at e; cases e; exact .right _ (jh q)
open Contract
theorem width (a : Tree) (r : List Tree) :
 ar (chain a r) = ar a + r.length := by
 induction r generalizing a with
 | nil => rfl
 | cons x r ih =>
   change ar (chain (app a x) r) = _
   rw [ih,ar,List.length_cons]; omega
theorem noRoot (a : Tree) (h : 3 < ar a) : root a = none := by
 unfold root
 split
 · simp [ar] at h
 · rfl
theorem carry (a b : Tree) (h : 3 ≤ ar a) (g : L a = some b) (r : List Tree) :
 L (chain a r) = some (chain b r) := by
 induction r generalizing a b with
 | nil => exact g
 | cons x r ih =>
   apply ih (app a x) (app b x) (by rw [ar]; omega)
   rw [L,noRoot _ (by rw [ar]; omega),g]
theorem active (a : Tree) (h : 3 ≤ ar a) :
 ∃ b, H a = some b ∧ L a = some b := by
 have e : chain S (args a []) = a := build a []
 have d := width S (args a [])
 rw [e,ar] at d
 match g : args a [] with
 | [] | [_] | [_,_] => rw [g] at d; simp at d; omega
 | f::j::x::r =>
   rw [g] at e
   refine ⟨chain (app (app f x) (app j x)) r,by rw [H,g];rfl,?_⟩
   rw [← e]
   exact carry (app (app (app S f) j) x) _ (by simp [ar]) rfl r

theorem inactive (a : Tree) (h : ar a < 3) : H a = none ∧ D a ≠ .yes := by
 have d := width S (args a [])
 rw [show chain S (args a []) = a from build a [],ar] at d
 constructor
 · rw [H]
   split
   · rename_i f j x r g
     rw [g] at d; simp at d; omega
   · rfl
 · rw [Ne,yes]
   rintro ⟨r,rfl⟩
   rw [width] at h; simp [ar] at h; omega
theorem permanent {a b : Tree} (h : ar a < 3) {i : Nat} (e : iter a i = some b) :
 ar b = ar a ∧ D b ≠ .yes := by
 suffices v : ar b = ar a from ⟨v,(inactive b (by omega)).2⟩
 induction i generalizing b with
 | zero => cases e; rfl
 | succ i ih =>
   rw [iter] at e
   cases g : iter a i with
   | none => rw [g] at e; contradiction
   | some c =>
     rw [g] at e
     have v := ih g
     exact (deficient (sound (a:=c) e) (by omega)).trans v
theorem sync (a : Tree) (i : Nat) :
 orbit a i = iter a i ∨ (orbit a i = none ∧ ∀ b, iter a i = some b → ar b < 3) := by
 induction i with
 | zero => exact Or.inl rfl
 | succ i ih =>
   rw [orbit,iter]
   have lose (b : Tree) (h : ar b < 3) : ∀ c, L b = some c → ar c < 3 := by
     intro c f; rw [deficient (sound f) h];exact h
   rcases ih with g|⟨g,f⟩
   · rw [g]
     cases iter a i with
     | none => exact Or.inl rfl
     | some b =>
       by_cases h : 3 ≤ ar b
       · obtain ⟨c,u,v⟩ := active b h
         exact Or.inl (u.trans v.symm)
       · exact Or.inr ⟨(inactive b (by omega)).1,lose b (by omega)⟩
   · rw [g]
     cases e : iter a i with
     | none => exact Or.inl rfl
     | some b => exact Or.inr ⟨rfl,lose b (f b e)⟩
theorem atTime (a : Tree) (i : Nat) (b : Tree) (h : 3 ≤ ar b) :
 orbit a i = some b ↔ iter a i = some b := by
 rcases sync a i with g|⟨g,f⟩
 · rw [g]
 · rw [g]
   exact iff_of_false (by simp) (fun u => Nat.not_lt_of_ge h (f b u))
theorem transfer (a : Tree) (i : Nat) (b : Tree) :
 (orbit a i = some b ∧ D b = .yes) ↔ (iter a i = some b ∧ D b = .yes) := by
 by_cases h : 3 ≤ ar b
 · rw [atTime a i b h]
 · simp [(inactive b (by omega)).2]
theorem equivalence (a : Tree) :
 (∃ i b, orbit a i = some b ∧ D b = .yes) ↔ (∃ i b, iter a i = some b ∧ D b = .yes) :=
 exists_congr fun i => exists_congr fun b => transfer a i b
theorem U4 {n : Nat} (T : Tape.TM n) (p : Fin n) (x : List Bool) :
 SizeH.nodes (Loader.E T p x) ≤ 100000 * (44*(n+x.length+1)+1)^3 ∧
 (Tape.stops T (input p x) ↔ ∃ i b, iter (Loader.E T p x) i = some b ∧ D b = .yes) := by
 obtain ⟨v,e⟩ := SizeH.U4 T p x
 simp only [← yes] at e
 exact ⟨v,e.trans (equivalence _)⟩
#print axioms active
#print axioms deficient
#print axioms permanent
#print axioms transfer
#print axioms U4
#check U4
end LeftmostH
