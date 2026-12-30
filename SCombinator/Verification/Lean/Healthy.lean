import VaultGrammar
namespace Lock
open Bare Bare.Tree OutputGuard LeftmostH Free
def Fit (x : Tree) := safe x ∧ plain x ∧ (∀ i, x ≠ key i) ∧ (∀ i, x ≠ tag i)
theorem init : Fit S := by simp [Fit,safe,plain,key,tag]
theorem push {x y : Tree} (p : Fit x) (q : Fit y) (a : y=S → ar x < 2)
 (k : ∀ i, app x y ≠ key i) : Fit (app x y) :=
 ⟨⟨p.1,q.1,fun v => .inl (a v),fun i v => (q.2.2.1 i v).elim⟩,p.2.2.2,k,
   fun i e => by unfold tag at e; cases e; exact q.2.2.1 i rfl⟩
theorem unary {x : Tree} (p : Fit x) : Fit (app S x) :=
 push init p (by simp [ar]) (by simp [key])
theorem safeTag (i : Bool) : safe (tag i) := by
 cases i <;> simp [safe,tag,key,core,ar,T]
theorem wrapped {x : Tree} (p : Fit x) (i : Bool) : Fit (Vault.wrap x i) := by
 refine ⟨⟨(unary p).1,safeTag i,by simp [tag],by simp [tag,key]⟩,
   (unary p).2.2.2,by simp [Vault.wrap,tag,key],by simp [Vault.wrap,tag]⟩
theorem stop : Fit J := by
 simp [Fit,J,M,F,T,safe,tag,key,core,ar,plain]
end Lock
namespace Vault
open Head45 Head45.Term
def Well (E : Env) := ∀ i, Lock.Fit (E i).1
theorem fit {x} {E : Env} (w : Well E) (h : Ok x) : Lock.Fit (put E x) := by
 induction h with
 | leaf => exact Lock.init
 | hole i => cases i with
   | zero => exact Lock.stop
   | succ k => exact Lock.wrapped (w k) _
 | one => exact Lock.unary Lock.init
 | two _ g ih =>
   exact Lock.push (Lock.unary ih) Lock.init (by simp [put,LeftmostH.ar]) (by
     intro i; simp [put,Lock.key,g E i])
 | app _ _ ne i j =>
   exact Lock.push i j (fun e => (nn E ne e).elim) (by
     intro k e; unfold Lock.key at e
     exact nn E ne (Bare.Tree.app.inj e).2)
theorem neutral {x} {E : Env} (w : Well E) (h : Ok x) :
 ∀ u, Free.Path (put E x) u → Lock.check u = none :=
 fun _ p => Lock.skip (Lock.forever p (fit w h).1 (fit w h).2.1)
end Vault
