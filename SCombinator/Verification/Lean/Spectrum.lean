import Erase
import Reader
namespace Spectrum
open Bare Bare.Tree ReadoutH Free
theorem drop (t : Tree) {b} (e : test t = some b) :
 ∃ u, Path t u ∧ test u = none ∧ ∀ q, join q (D u) = join q (D t) := by
 unfold test at e
 split at e
 · refine ⟨_,Path.pair (Path.pair (.more (.here S S S) (.nil _)) (.nil _)) (.nil _),rfl,?_⟩
   intro q; cases q <;> rfl
 · refine ⟨_,Path.pair (Path.pair (.more (.here S S S) (.nil _)) (.nil _)) (.nil _),rfl,?_⟩
   intro q; cases q <;> rfl
 · contradiction
theorem delete (t : Tree) (w : List Bool) (h : List.Sublist w (out t)) :
 ∃ u, Path t u ∧ D u = D t ∧ out u = w := by
 induction t generalizing w with
 | S =>
   have : w = [] := List.sublist_nil.mp h
   exact ⟨_,.nil S,rfl,this.symm⟩
 | app a t ih _ =>
   cases e : test t with
   | none =>
     simp [out,emit,e] at h
     obtain ⟨v,p,d,g⟩ := ih _ h
     exact ⟨_,p.pair (.nil t),by rw [D,d,D],by simp [out,emit,e,g]⟩
   | some b =>
     change List.Sublist w (emit t ++ out a) at h
     rw [emit,e] at h
     change List.Sublist w (b::out a) at h
     cases h with
     | cons _ h =>
       obtain ⟨v,p,d,g⟩ := ih _ h
       obtain ⟨u,s,r,f⟩ := drop t e
       exact ⟨_,p.pair s,by rw [D,d,f,D],by simp [out,emit,r,g]⟩
     | cons_cons _ h =>
       obtain ⟨v,p,d,g⟩ := ih _ h
       exact ⟨_,p.pair (.nil t),by rw [D,d,D],by simp [out,emit,e,g]⟩
theorem spectrum {n} (T : Tape.TM n) (p : Fin n) (x y w : List Bool)
 (h : LogProof.Result T (Contract.input p (frame x)) y) (s : List.Sublist w y) :
 ∃ u, Path (Unified.seed T p x) u ∧ D u = .yes ∧ out u = w := by
 obtain ⟨i,t,e,d,g⟩ := (Unified.allOrders T p x y).1.mp h
 rw [← g] at s
 obtain ⟨u,a,b,c⟩ := delete t w s
 exact ⟨_,(Free.path e).trans a,b.trans d,c⟩
#print axioms spectrum
end Spectrum
