import Matrix
namespace Cone
open Free Bare Bare.Tree Contract SizeH
variable {a b c : Tree}
theorem compose {l m n} (p : Rel l m) (q : Rel m n) : Rel l n := by
 induction p generalizing n with
 | nil => cases q; exact .nil
 | cons f _ ih => cases q with | cons g s => exact .cons (f.trans g) (ih s)

theorem splitPath (p : Path a b) :
 Rel (args a []) (args b []) ∨ ∃ c, H a = some c ∧ Path c b := by
 induction p with
 | nil => exact .inl (Free.same _)
 | more h p ih =>
   rcases splitStep h [] with f|r
   · exact .inr ⟨_,f,p⟩
   rcases ih with g|⟨c,e,t⟩
   · exact .inl (compose r g)
   obtain ⟨d,k,u⟩ := commute r e
   exact .inr ⟨_,k,u.trans t⟩
theorem factorAll {a b : Tree} (p : Path a b) :
 ∃ i y, orbit a i = some y ∧ Rel (args y []) (args b []) := by
 rcases splitPath p with d|⟨c,f,g⟩
 · exact ⟨0,_,rfl,d⟩
 have gt := grows (headStep f)
 have ls := le g
 obtain ⟨i,y,h,u⟩ := factorAll g
 exact ⟨i+1,y,by rw [Free.shift f]; exact h,u⟩
termination_by (nodes b - nodes a, weight a)
decreasing_by
 by_cases t : nodes a = nodes c
 · have u := gt.2 t
   rw [t]
   exact Prod.Lex.right _ u
 · apply Prod.Lex.left; omega
theorem rebuildPath (h : Rel (args a []) (args b [])) : Path a b := by
 have g := under (.nil S) h
 have e (x : Tree) : chain S (args x []) = x := build x []
 rwa [e,e] at g
theorem keep (h : Rel (args a []) (args b [])) (d : D a = .yes) : D b = .yes := by
 obtain ⟨r,rfl⟩ := (yes _).mp d
 rw [argsChain] at h
 have eq : chain S (args b []) = b := build b []
 generalize args b [] = l at h eq
 simp only [args] at h
 have rigid {x} (p : Path S x) : x = S := by cases p with
   | nil => rfl
   | more e => cases e
 cases h with
 | cons f h => cases h with
   | cons g h => cases h with
     | cons x q =>
       rw [rigid f,rigid g,rigid x] at eq
       exact (yes _).mpr ⟨_,eq.symm⟩

def Single (a u : Tree) :=
 (∃ i, orbit a i = some u) ∧ D u = .yes ∧
 ∀ i y, orbit a i = some y → D y = .yes → y = u
theorem cone {u} (h : Single a u) (b : Tree) :
 Path a b ∧ D b = .yes ↔ Rel (args u []) (args b []) := by
 constructor
 · rintro ⟨p,d⟩
   obtain ⟨i,y,e,r⟩ := factorAll p
   rw [h.2.2 i y e (reflects r d)] at r
   exact r
 · intro r
   obtain ⟨i,e⟩ := h.1
   exact ⟨(path e).trans (rebuildPath r),keep r h.2.1⟩
theorem criterion {u} (h : Single a u) {α : Type} (read : Tree → α) :
 (∀ b, Path a b → D b = .yes → read b = read u) ↔
 (∀ b, Rel (args u []) (args b []) → read b = read u) := by
 constructor
 · intro f b r
   obtain ⟨p,d⟩ := (cone h b).mpr r
   exact f b p d
 · exact fun f b p d => f b ((cone h b).mp ⟨p,d⟩)
#print axioms criterion
end Cone
