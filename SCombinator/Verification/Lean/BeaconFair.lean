import Beacon
namespace Beacon
open Bare Bare.Tree OutputGuard LeftmostH Free Contract
variable {n : Nat} {R : List Bool → Prop} {a b c u t : Tree} {w : List Bool}
def Within (a : Tree) (n : Nat) := ∃ i t, i ≤ n ∧ orbit a i = some t ∧ On t
theorem now (h : On a) (n : Nat) : Within a n := ⟨0,a,Nat.zero_le _,rfl,h⟩
theorem later (h : Within a n) : Within a (n+1) := by
 obtain ⟨i,t,g,e,z⟩ := h
 exact ⟨i,t,by omega,e,z⟩
theorem expose (h : Within a (n+1)) (v : ¬ On a) :
 ∃ d, H a = some d ∧ Within d n := by
 obtain ⟨i,t,g,e,z⟩ := h
 cases i with
 | zero => simp [orbit] at e; subst t; contradiction
 | succ i =>
   cases f : H a with
   | some d => exact ⟨d,rfl,i,t,by omega,by rwa [shift f] at e,z⟩
   | none =>
     have bad (k : Nat) : orbit a (k+1) = none := by
       induction k with
       | zero => exact f
       | succ k ih => rw [orbit,ih]; rfl
     rw [bad] at e; contradiction
theorem pushH (k : Rel (args a []) (args b [])) (e : H a = some c) :
 ∃ d, H b = some d ∧ Path c d := by
 unfold H at *
 generalize args a [] = r at *
 generalize args b [] = s at *
 cases k with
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
theorem delay (h : Cert u R) (p : Path u a) (g : Within a n) (k : Path a b) :
 Within b n := by
 induction n generalizing a b with
 | zero =>
   obtain ⟨i,t,j,e,z⟩ := g
   have : i = 0 := by omega
   subst i; simp [orbit] at e; subst t
   exact now (persist h p z k).1 _
 | succ n ih =>
   by_cases f : On a
   · exact now (persist h p f k).1 _
   obtain ⟨d,e,y⟩ := expose g f
   have pd := p.trans (.more (headStep e) (.nil _))
   rcases Cone.splitPath k with m|⟨_,r,w⟩
   · obtain ⟨z,l,v⟩ := pushH m e
     obtain ⟨i,t,j,a1,g1⟩ := ih pd y v
     exact ⟨i+1,t,by omega,by rwa [shift l],g1⟩
   · rw [e] at r; cases r
     exact later (ih pd y w)
def Progress (a b : Tree) := ∃ d, H a = some d ∧ Path d b
theorem gain (h : Cert u R) (p : Path u a) (g : Within a (n+1)) (k : Progress a b) :
 Within b n := by
 obtain ⟨d,e,y⟩ := k
 have pa : Path a d := .more (headStep e) (.nil _)
 by_cases v : On a
 · exact now (persist h p v (pa.trans y)).1 _
 obtain ⟨t,f,z⟩ := expose g v
 rw [e] at f; cases f
 exact delay h (p.trans pa) z y

/-- Each observed round may include arbitrarily many ordinary steps. -/
def Fair (f : Nat → Tree) :=
 (∀ i, Path (f i) (f (i+1))) ∧
 ∀ i, ∃ j, i ≤ j ∧ (H (f j) = none ∨ Progress (f j) (f (j+1)))
theorem span {f : Nat → Tree} (p : ∀ i, Path (f i) (f (i+1))) {i j : Nat} (l : i≤j) :
 Path (f i) (f j) := by
 induction j with
 | zero =>
   obtain rfl : i=0 := by omega
   exact .nil _
 | succ j ih =>
   by_cases v : i=j+1
   · subst i; exact .nil _
   exact (ih (by omega)).trans (p _)
theorem fairHit {f : Nat → Tree} (h : Cert (f 0) R) (q : Fair f)
 (i : Nat) (g : Within (f i) n) : ∃ j, i≤j ∧ On (f j) := by
 induction n generalizing i with
 | zero =>
   obtain ⟨k,t,l,e,z⟩ := g
   obtain rfl : k=0 := by omega
   simp [orbit] at e; subst t; exact ⟨_,Nat.le_refl _,z⟩
 | succ n ih =>
   obtain ⟨j,l,v⟩ := q.2 i
   have k := delay h (span q.1 (Nat.zero_le i)) g (span q.1 l)
   by_cases b : On (f j)
   · exact ⟨_,l,b⟩
   rcases v with v|v
   · obtain ⟨_,r,_⟩ := expose k b
     rw [v] at r; contradiction
   obtain ⟨m,e,d⟩ := ih (j+1) (gain h (span q.1 (Nat.zero_le j)) k v)
   exact ⟨m,by omega,d⟩
theorem fair (T : Tape.TM n) (q : Fin n) (x y : List Bool) (f : Nat → Tree)
 (start : f 0 = seed T q x) (g : Fair f) :
 LogProof.Result T (Contract.input q (ReadoutH.frame x)) y ↔
 ∃ j, ∀ k, j ≤ k → On (f k) ∧ Durable.read (f k) = y := by
 have h := certified T q x
 rw [← start] at h
 constructor
 · intro r
   obtain ⟨i,t,e,_,v,_,_⟩ := (h.1 _ r).event
   obtain ⟨j,_,z⟩ := fairHit h g 0 (n:=i) ⟨i,t,Nat.le_refl _,e,v⟩
   refine ⟨j,fun k l => ?_⟩
   obtain ⟨a,b,c⟩ := persist h (span g.1 (Nat.zero_le j)) z (span g.1 l)
   exact ⟨a,b.trans (Vault.uniqueResult c r)⟩
 · rintro ⟨j,v⟩
   obtain ⟨k,b⟩ := v j (Nat.le_refl _)
   rw [← b]
   exact (persist h (span g.1 (Nat.zero_le j)) k (.nil _)).2.2
#print axioms fair
end Beacon
