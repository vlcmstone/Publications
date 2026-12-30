import Reflection
import Strict
namespace Reflection
open Head45 Head45.Term Return47 Multi
variable {a b : Term} {pre l : W}
theorem replay (h : Steps a b) : ∃ n, run n (spine a []) = some (spine b []) := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step f g x t _ ih =>
    obtain ⟨n,k⟩ := ih
    rw [sp] at k
    exact ⟨n+1,by rw [sp]; exact k⟩
theorem exact (h : Fixed pre) : Hit Reach pre a ↔ Strict.hits pre (spine a []) := by
  rw [reflectHit h]
  constructor
  · rintro ⟨r,k⟩
    obtain ⟨n,e⟩ := replay k
    rw [sp] at e
    exact ⟨n,_,e,rfl,r,rfl⟩
  · rintro ⟨n,⟨u,v⟩,e,b,r,c⟩
    change u = S at b
    change v = pre ++ r at c
    subst u v
    have d := sound e
    rw [treeSp] at d
    exact ⟨r,d⟩
def Locked (z : Strict.Sp) := z.1 = S ∧ Safe z.2
theorem locked {s t : Strict.Sp} {n : Nat} (h : Locked s) (k : run n s = some t) : Locked t := by
  induction n generalizing s with
  | zero => simp [run] at k; subst s; exact h
  | succ n ih =>
    rcases s with ⟨u,l⟩
    obtain ⟨e,g⟩ := h
    change u = S at e
    subst u
    match l with
    | [] | [_] | [_,_] => simp [run] at k
    | a::b::c::l =>
      obtain ⟨r,u,j⟩ := trap (a:=a) (b:=b) (c:=c) (l:=l) g
      apply ih (s:=(S,r)) ⟨rfl,j⟩
      rw [← u]
      exact k
theorem past {s t : Strict.Sp} {i n : Nat} (h : Strict.target (target i) s)
    (k : run (n+1) s = some t) : Locked t := by
  rcases s with ⟨a,l⟩
  obtain ⟨e,r,v⟩ := h
  change a = S at e
  change l = A :: mark i :: r at v
  subst a l
  cases r with
  | nil => simp [run] at k
  | cons x r =>
    exact locked (n:=n) (s:=(S,F::F::F::x::(mark i ⬝ x)::r))
      ⟨rfl,.main .base (.full .base) .base⟩ k
def Returns (a : Term) := ∀ n : Nat, ∃ k s, n < k ∧ run k (spine a []) = some s ∧ ¬ Locked s
theorem exclude (h : Returns a) (i : Nat) : ¬ Hit Reach (target i) a := by
  intro hit
  obtain ⟨n,s,e,b⟩ := (exact (rigid i)).mp hit
  obtain ⟨k,t,g,f,c⟩ := h n
  obtain ⟨j,rfl⟩ : ∃ j, k = n + (j+1) := ⟨k-n-1,by omega⟩
  rw [seq,e] at f
  exact c (past b f)
structure Machine (X : Type) where
  step : X → X
  halt : X → Prop
  repr : X → Strict.Sp → Prop
  stop : ∀ x s, repr x s → halt x → Strict.hits (target 0) s
  tick : ∀ x s, repr x s → ¬ halt x →
    ∃ k t, 0 < k ∧ run k s = some t ∧ repr (step x) t ∧ ¬ Locked t
variable {X : Type} (M : Machine X)
def Ends (x : X) := ∃ n, M.halt (Cursor.run M.step n x)
theorem transfer {x : X} (init : M.repr x (spine a [])) :
    Hit Reach (target 0) a ↔ Ends M x := by
  constructor
  · intro hit
    apply Classical.byContradiction; intro fail
    refine exclude ?_ 0 hit
    intro n
    suffices ∀ j, ∃ k s, j ≤ k ∧ run k (spine a []) = some s ∧
        M.repr (Cursor.run M.step j x) s ∧ (0 < j → ¬ Locked s) by
      obtain ⟨k,s,g,f,_,v⟩ := this (n+1)
      exact ⟨k,s,g,f,v (by omega)⟩
    intro j
    induction j with
    | zero => exact ⟨0,_,by omega,rfl,init,by simp⟩
    | succ j ih =>
      obtain ⟨k,s,g,f,u,_⟩ := ih
      obtain ⟨d,t,b,c,e,l⟩ := M.tick _ _ u (fun h => fail ⟨j,h⟩)
      exact ⟨k+d,t,by omega,by rw [seq,f]; exact c,e,fun _ => l⟩
  · rintro ⟨n,h⟩
    apply (exact (rigid 0)).mpr
    suffices ∀ x s, M.repr x s → M.halt (Cursor.run M.step n x) → Strict.hits (target 0) s from
      this _ _ init h
    clear h init
    induction n with
    | zero => exact fun x s r u => M.stop x s r u
    | succ n ih =>
      intro x s r u
      by_cases hx : M.halt x
      · exact M.stop _ _ r hx
      obtain ⟨k,t,_,f,v,_⟩ := M.tick _ _ r hx
      have eq (m : Nat) : Cursor.run M.step (m+1) x = Cursor.run M.step m (M.step x) := by
        induction m with
        | zero => rfl
        | succ m i => exact congrArg M.step i
      rw [eq] at u
      obtain ⟨j,y,b,c⟩ := ih _ _ v u
      exact ⟨k+j,y,by rw [seq,f]; exact b,c⟩
#print axioms transfer
end Reflection
namespace Reflection
open Registers Head45 Head45.Term Return47 Multi
theorem entryFree (s : W) : ¬ Locked (spine emit s) := by
  rintro ⟨_,h⟩
  change Safe ((S ⬝ _) :: _ :: s) at h
  cases h with
  | main i _ _ => exact (notSingle i).2 _ rfl
theorem zeroReturn {w : List Edit} {m : Nat} (h : Run w (m+1) 0) (p q : Term) :
    ∃ z, Go (both w o q p) p z ∧ Via z (data w o q) ∧ Routes60.Next z (data w o q) := by
  obtain ⟨a,k,b,_⟩ := testY h o (checkX p) q
  have t0 : Go (o ⬝ a) a (t a) := ⟨3,fun _ => ⟨_,rfl⟩⟩
  obtain ⟨z,u,i,j⟩ := Registers.recover (g:=o) (p:=p) (q:=q) h a
  exact ⟨z,((k.thenGo t0).thenGo (b a)).thenGo u,i,j⟩
theorem uniformWrite {w : List Edit} {m n : Nat} (h : Run w (m+1) n)
    (e : Edit) (j q : Term) :
    let p := write e j
    ∃ z, Go (both w o q p) p z ∧ Via z (data w o q) ∧ Routes60.Next z (data w o q) ∧
      Go (p ⬝ z) (cell o (Routes60.cells (body e) z)) (s (Callback.checkpoint (wrap e j z))) := by
  cases n with
  | zero =>
    obtain ⟨z,k,b,c⟩ := zeroReturn h (write e j) q
    exact ⟨z,k,b,c,startWrite e j z⟩
  | succ n =>
    obtain ⟨_,z,a,b,c,d,f⟩ := twice h e o q j
    exact ⟨z,a.thenGo b,c,d,f⟩
#print axioms uniformWrite
end Reflection
