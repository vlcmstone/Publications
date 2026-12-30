import Registers
namespace Registers
open Head45 Head45.Term Return47 Routes60 Dir Indexed Callback Edit
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
variable {w : List Edit} {m n : Nat} {p q g x : Term}
theorem recover (h : Run w (m+1) n) (v : Term) :
    ∃ z, Go (store w g (checkX p) q ⬝ t v) p z ∧
      Via z (data w g q) ∧ Next z (data w g q) := by
  let a := Bank49.H (data w g q) v
  have b : Go (store w g (checkX p) q ⬝ t v) (loan 10) (K p a) :=
    ⟨17,fun _ => ⟨_,rfl⟩⟩
  obtain ⟨z,k⟩ := probeX h ((Preserve.kv p _).chain (Preserve.hv (data w g q) v))
    (show Next (K p a) (K p a) from fun _ => ⟨0,fun _ => ⟨_,rfl⟩⟩)
  simp only [Nat.succ_ne_zero, ↓reduceIte] at k
  have l : Go (K p a ⬝ t z) p (Bank49.H a z) := ⟨11,fun _ => ⟨_,rfl⟩⟩
  exact ⟨_,(b.thenGo k).thenGo l,(Preserve.hv a z).chain (Preserve.hv _ _),
    fun i => (Bank49.ht _ _ i).thenGo (Bank49.ht _ _ i)⟩
def body (e : Edit) := code e ++ cut ++ [a0]
def write (e : Edit) (j : Term) := make (a0 :: body e) (install emit (rows j ++ [Head45.w,f0]))
def wrap (e : Edit) (j x : Term) := K j (cell o (cells (body e) x))
theorem startWrite (e : Edit) (j x : Term) :
    Go (write e j ⬝ x) (cell o (cells (body e) x)) (s (checkpoint (wrap e j x))) := by
  exact (fold (a0 :: body e) _ x).thenGo ⟨48,fun _ => ⟨_,rfl⟩⟩
theorem returnWriter (e : Edit) (j x : Term) :
    ∃ v, Go (write e j ⬝ x) x (t v) := by
  let c := checkpoint (wrap e j x)
  let a := cells (body e) x
  have b : Go (cell o a ⬝ s c) o (view a (s c)) := ⟨3,fun _ => ⟨_,rfl⟩⟩
  have l := pushL (body e) (show Left x [] x from fun _ => ⟨0,fun _ => ⟨_,rfl⟩⟩)
  rw [List.append_nil] at l
  have k : At (write e j ⬝ x) x c A (body e) [] :=
    ⟨_,((startWrite e j x).thenGo b).thenGo (show Go (o ⬝ view a (s c)) (view a (s c))
      (t (view a (s c))) from ⟨3,fun _ => ⟨_,rfl⟩⟩),
      passL (fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩) l,
      show Via (view a (s c)) c from ⟨fun _ => ⟨8,fun _ => ⟨_,rfl⟩⟩,
      fun _ => ⟨7,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨6,fun _ => ⟨_,rfl⟩⟩⟩⟩
  unfold body at k
  rw [List.append_assoc] at k
  obtain ⟨v,f,k1,_⟩ := la (l:=[]) (clear (emitOne e k))
  exact ⟨v,f.thenGo (k1 v)⟩
theorem twice (h : Run w (m+1) (n+1)) (e : Edit) (g q j : Term) :
    let p := write e j
    ∃ x z, Go (both w g q p) p x ∧ Go (p ⬝ x) p z ∧
      Via z (data w g q) ∧ Next z (data w g q) ∧
      Go (p ⬝ z) (cell o (cells (body e) z)) (s (checkpoint (wrap e j z))) := by
  obtain ⟨x,a,b⟩ := joint h g q (write e j)
  obtain ⟨v,c⟩ := returnWriter e j x
  obtain ⟨z,d,f,i⟩ := recover (g:=g) (q:=q) (p:=write e j) h v
  exact ⟨x,z,by simpa only [Nat.succ_ne_zero, ↓reduceIte] using a,
    (c.thenGo ((b (by omega) (by omega)).2 v)).thenGo d,f,i,startWrite _ _ _⟩
#print axioms twice
end Registers
