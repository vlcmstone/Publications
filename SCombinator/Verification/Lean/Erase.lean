import Unified
namespace Erase
open Bare Bare.Tree ReadoutH OutputGuard Free
theorem wipe (t : Tree) : ∃ u, Path t u ∧ test u = none := by
 by_cases h : test t = none
 · exact ⟨_,.nil _,h⟩
 unfold test at h
 split at h
 · exact ⟨_,Path.pair (Path.pair (.more (.here S S S) (.nil _)) (.nil _)) (.nil _),rfl⟩
 · exact ⟨_,Path.pair (Path.pair (.more (.here S S S) (.nil _)) (.nil _)) (.nil _),rfl⟩
 · contradiction

theorem suffix (a : Tree) (r : List Tree) (e : D a = .yes) (h : out a = []) :
 ∃ z, Path (Contract.chain a r) z ∧ D z = .yes ∧ out z = [] := by
 induction r generalizing a with
 | nil => exact ⟨_,.nil a,e,h⟩
 | cons t r ih =>
   obtain ⟨u,p,g⟩ := wipe t
   obtain ⟨z,k,f,b⟩ := ih (app a u) (by rw [D,e]; rfl) (by simp [out,emit,g,h])
   exact ⟨_,(under ((Path.nil a).pair p) (Free.same r)).trans k,f,b⟩
theorem destroy (a : Tree) (e : D a = .yes) :
 ∃ z, Path a z ∧ D z = .yes ∧ out z = [] := by
 obtain ⟨l,rfl⟩ := (Contract.yes _).mp e
 exact suffix M l rfl rfl
theorem loss {n} (T : Tape.TM n) (p : Fin n) (x : List Bool)
 (h : Tape.stops T (Contract.input p (frame x))) :
 ∃ z, Path (Unified.seed T p x) z ∧ D z = .yes ∧ out z = [] := by
 obtain ⟨a,r,e⟩ := (Unified.freeDomain T p x).mp h
 obtain ⟨z,s,g,k⟩ := destroy a e
 exact ⟨z,r.trans s,g,k⟩
#print axioms loss
end Erase