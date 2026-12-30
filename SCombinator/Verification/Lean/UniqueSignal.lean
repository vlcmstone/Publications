import Timing
namespace UniqueSignal
open Bare Bare.Tree LeftmostH OutputGuard Contract LogProof Stride
set_option maxHeartbeats 3000000
variable {d n i : Nat} {s u a : Tree} {l : List Tree}
theorem ne (h : V a) : a ≠ S := by cases h <;> simp [F,Y]
theorem safe (h : after a) : ¬ Dup a := by
 rcases h with ⟨v,x,y,r,hv,hx,hy,rfl⟩|⟨r,rfl|rfl⟩
 · induction hv generalizing x y r with
   | f => exact noDup S S x (y::r) (ne hx)
   | y => exact noDup S F F (x::y::r) (by simp [F])
   | s => exact noDup _ x y r (ne hy)
   | a _ hw ih _ => exact ih _ x (y::r) hw hx
 · exact noDup S T F (F::r) (by simp [F])
 · exact noDup F (app T F) F r (by simp [F])
theorem never (r : List Tree) (i : Nat) :
 ∃ b, iter (chain J r) (i+1) = some b ∧ after b := by
 induction i with
 | zero => exact ⟨_,carry J first (by decide) rfl r,.inr ⟨r,.inl rfl⟩⟩
 | succ i ih =>
   obtain ⟨b,e,h⟩ := ih
   obtain ⟨c,u,v⟩ := (stable h).2
   exact ⟨c,by rw [iter,e]; exact u,v⟩
theorem only (h : Trace n s (chain J l)) (e : iter s i = some a) (b : Dup a) : i=n := by
 generalize z : chain J l = t at h
 induction h generalizing i with
 | nil =>
   subst_vars
   cases i with
   | zero => rfl
   | succ i =>
     obtain ⟨v,g,k⟩ := never l i
     rw [g] at e; cases e; exact (safe k b).elim
 | step c g _ ih =>
   cases i with
   | zero => simp [iter] at e; subst a; exact (c.2 b).elim
   | succ i => rw [nextIter g] at e; exact congrArg Nat.succ (ih e z)
theorem firstAt {r : Table d} {c : Nat → Store d} {vs : List (Update d)}
 (lab : Labels d) (h : Legal r c) (g : Models (c 0) vs)
 (e : iter (compiled lab r vs) i = some a) (b : Dup a) :
 ∀ j, j<i → ∀ y, iter (compiled lab r vs) j = some y → ¬ Dup y := by
 by_cases p : ∃ t, choose (c t) r = none
 · obtain ⟨t,f⟩ := firstOf p
   obtain ⟨_,_,_,z⟩ := deposit lab g h t f.2 f.1
   rw [only z e b]; exact z.before
 obtain ⟨_,_,_,bound,f,_⟩ := advance lab g h (i+1) (fun j _ t => p ⟨j,t⟩)
 obtain ⟨_,_,_,z⟩ := f (init (bootOK lab r vs) [] (by simp [tail])) .nil
 exact (z.before i (by omega) a e b).elim

def Reads (R : Tree → Nat → Option Tree) (a : Tree) (y : List Bool) :=
 ∃ i t, R a i = some t ∧ Dup t ∧ ReadoutH.out t = y
open Pack Unified
theorem unguarded {r : Table d} {c : Nat → Store d} (lab : Labels d) (h : Legal r c) (y : List Bool) :
 let t := packedSeed lab r (c 0)
 Reads iter t y ↔ FirstDup iter t y := by
 let p := keys r
 let s := packRows p r
 let v := c 0 ∘ p
 have b : Packed p r s := packed r
 have l : Legal s (fun i => c i ∘ p) := by
   intro i w e
   rcases lookup b (c i) with u|⟨x,y,u,z,f⟩
   · rw [u.2] at e; contradiction
   rw [z] at e; cases e
   exact preserves f (h i x u)
 have g := model v (distance v)
 have same : point v (distance v) = v := by
   funext i
   have := Pack.enough v i
   simp [point]; split <;> omega
 rw [same] at g
 constructor
 · rintro ⟨i,t,e,d,f⟩
   exact ⟨i,t,e,d,f,firstAt (lab ∘ p) l g e d⟩
 · rintro ⟨i,t,e,d,f,_⟩; exact ⟨i,t,e,d,f⟩
open Tape
theorem direct (T : TM n) (q : Fin n) (x y : List Bool) :
 let t := Unified.seed T q x
 let R := Result T (input q (ReadoutH.frame x)) y
 (R ↔ Reads orbit t y) ∧ (R ↔ Reads iter t y) := by
 let w := ReadoutH.frame x
 let P := prog (Loader.extend (finish T) (src q) w)
 let lab := marks (extendPrint w (printer n))
 let v := boundary (Loader.blank (n+2) w)
 have z := (allOrders T q x y).2.2.2.trans (unguarded lab (RM.legal P v) y).symm
 refine ⟨z.trans ?_,z⟩
 constructor
 · rintro ⟨i,t,e,d,f⟩; exact ⟨i,t,(dupTime _ _ _ d).mpr e,d,f⟩
 · rintro ⟨i,t,e,d,f⟩; exact ⟨i,t,(dupTime _ _ _ d).mp e,d,f⟩
#print axioms direct
open SizeH
theorem delta (x y : Tree) (r : List Tree) :
 nodes (chain x r) + nodes y = nodes (chain y r) + nodes x := by
 induction r generalizing x y with
 | nil => simp [chain,Nat.add_comm]
 | cons t r ih =>
   have h := ih (app x t) (app y t)
   simp only [nodes] at h
   change nodes (chain (app x t) r) + _ = nodes (chain (app y t) r) + _
   omega
theorem flat (x : Tree) :
 Dup x ↔ ∃ z, H x = some z ∧ nodes z = nodes x := by
 have b : chain S (args x []) = x := build x []
 unfold H Dup
 match e : args x [] with
 | [] | [_] | [_,_] => simp
 | f::g::t::r =>
   rw [e] at b
   change chain (app (app (app S f) g) t) r = x at b
   have h := delta (app (app (app S f) g) t) (app (app f t) (app g t)) r
   rw [b] at h
   unfold chain at h
   simp only [nodes] at h
   simp [rebuild]
   cases t with
   | S => simp only [nodes] at h; simp; omega
   | app l u =>
     have v : nodes l > 0 := by cases l <;> simp [nodes]
     simp only [nodes] at h
     simp; omega
#print axioms flat
end UniqueSignal