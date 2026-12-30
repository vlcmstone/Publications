import OneSeed
namespace Durable
open Bare Bare.Tree OutputGuard Free Contract Lock
variable {x y a b : Tree} {w : List Bool} {r : List Tree}
theorem safeV (h : V a) : Fit a := by
 induction h with
 | f => simp [Fit,plain,tag,key,core,F,T,safe,LeftmostH.ar]
 | y => simp [Fit,plain,tag,key,core,Y,F,T,safe,LeftmostH.ar]
 | s _ ih => exact unary ih
 | a _ g i j =>
   apply push i j (fun e => (UniqueSignal.ne g e).elim)
   intro k e; exact UniqueSignal.ne g (app.inj e).2
theorem idle (f : Fit a) (l : Notes r w) : Notes (a::r) w :=
 .admin a (fun _ p => skip (Lock.forever p f.1 f.2.1)) l
theorem pre (v : V a) (l : Notes r w) : Notes (args a r) w := by
 induction v generalizing r with
 | f => exact idle Lock.init (idle Lock.init l)
 | y => exact idle Lock.init (idle (safeV .f) (idle (safeV .f) l))
 | s h _ => exact idle (safeV h) l
 | a _ g ih _ => exact ih (idle (safeV g) l)
def Phase (a : Tree) (w : List Bool) :=
 ∃ v x y r, V v ∧ V x ∧ V y ∧ Notes r w ∧ a = chain (app (app v x) y) r
def Stage (a : Tree) (w : List Bool) :=
 Phase a w ∨ ∃ r, Notes r w ∧ (a=chain J r ∨ a=chain first r ∨ a=chain second r)
theorem ready (h : Stage a w) : Notes (args a []) w := by
 rcases h with ⟨v,x,y,r,hv,g,k,l,rfl⟩|⟨r,l,rfl|rfl|rfl⟩
 · rw [argsChain,List.append_nil]
   rw [args,args]
   exact pre hv (idle (safeV g) (idle (safeV k) l))
 · rw [argsChain,List.append_nil]
   exact idle Lock.init (idle Lock.init (idle Lock.init (idle (safeV .f) (idle (safeV .f) l))))
 · rw [argsChain,List.append_nil]
   exact idle Lock.init (idle (unary Lock.init) (idle (safeV .f) (idle (safeV .f) l)))
 · rw [argsChain,List.append_nil]
   have h : Fit (app T F) := by simp [Fit,plain,tag,key,core,F,T,safe,LeftmostH.ar]
   exact idle (safeV .f) (idle h (idle (safeV .f) l))
theorem tick (h : Stage a w) : ∃ t, H a = some t ∧ Stage t w := by
 rcases h with ⟨v,x,y,r,hv,g,k,l,rfl⟩|⟨r,l,rfl|rfl|rfl⟩
 · induction hv generalizing x y r with
   | f =>
     refine ⟨chain (app (app (app S x) (app S x)) y) r,?_,.inl ⟨_,_,_,_,.s g,.s g,k,l,rfl⟩⟩
     rw [H,argsChain,List.append_nil]; rfl
   | y =>
     refine ⟨chain (app (app (app S F) (app F F)) x) (y::r),?_,
       .inl ⟨_,_,_,_,.s .f,.a .f .f,g,idle (safeV k) l,rfl⟩⟩
     rw [H,argsChain,List.append_nil]; rfl
   | s hv _ =>
     refine ⟨chain (app (app _ y) (app x y)) r,?_,.inl ⟨_,_,_,_,hv,k,.a g k,l,rfl⟩⟩
     rw [H,argsChain,List.append_nil]; rfl
   | a _ u ih _ => exact ih _ _ _ u g (idle (safeV k) l)
 · refine ⟨chain first r,?_,.inr ⟨_,l,.inr (.inl rfl)⟩⟩
   rw [H,argsChain,List.append_nil]; rfl
 · refine ⟨chain second r,?_,.inr ⟨_,l,.inr (.inr rfl)⟩⟩
   rw [H,argsChain,List.append_nil]; rfl
 · refine ⟨chain (app (app F F) Y) r,?_,.inl ⟨_,_,_,_,.f,.f,.y,l,rfl⟩⟩
   rw [H,argsChain,List.append_nil]; rfl
def read (a : Tree) := Lock.read (args a [])
theorem forever (h : Notes r w) (p : Path (chain J r) b) : read b = w := by
 obtain ⟨i,t,e,g⟩ := Cone.factorAll p
 apply Lock.stable _ g
 apply ready
 clear g p
 induction i generalizing t with
 | zero => simp [orbit] at e; subst t; exact .inr ⟨_,h,.inl rfl⟩
 | succ i ih =>
   rw [orbit] at e
   cases f : orbit (chain J r) i with
   | none => rw [f] at e; contradiction
   | some a =>
     obtain ⟨u,x,z⟩ := tick (ih _ f)
     rw [f] at e
     change H a = some t at e
     rw [x] at e; cases e; exact z
end Durable
namespace Durable
open Bare Bare.Tree OutputGuard Free Contract Lock Stride
variable {n d : Nat} {s : Nat → Store d} {r : Table d} {vs : List (Update d)}
 {a b : Tree} {l : List Tree} {w : List Bool}
theorem residual (h : LogProof.Trace n a (chain J l))
 (p : Path a b) (d : D b = .yes) : Path (chain J l) b := by
 obtain ⟨i,y,e,g⟩ := Cone.factorAll p
 have f := (LeftmostH.transfer _ _ _).mp ⟨e,reflects g d⟩
 obtain ⟨j,_,z⟩ := h.first f.1 f.2
 cases j with
 | zero => simp [LeftmostH.iter] at z; subst y; exact Cone.rebuildPath g
 | succ j =>
   obtain ⟨_,a,c⟩ := (unique l).2 j
   rw [a] at z; cases z; rw [c] at f; cases f.2

theorem retain (lab : Vault.Labels d) (g : Models (s 0) vs) (h : Legal r s)
 (p : Path (Vault.compiled lab r vs) b) (v : D b = .yes) (t : Tree) (more : Path b t) :
 Durable.read t = Vault.read b := by

   have e : ∃ i, choose (s i) r = none := by
     apply Classical.byContradiction
     intro no
     obtain ⟨i,y,o,t⟩ := Cone.factorAll p
     have a := (LeftmostH.transfer _ _ _).mp ⟨o,reflects t v⟩
     obtain ⟨_,_,_,bound,f,_⟩ := Vault.advance lab g h (i+1) (fun j _ t => no ⟨j,t⟩)
     obtain ⟨_,_,_,z⟩ := f (Vault.well lab r) (Vault.init (Vault.bootOK lab r vs) [] (by simp [Vault.tail])) .nil
     obtain ⟨j,c,_⟩ := z.first a.1 a.2
     omega
   obtain ⟨i,f⟩ := LogProof.firstOf e
   obtain ⟨_,_,k,z⟩ := Vault.deposit lab g h i f.2 f.1

   exact (Durable.forever k ((residual z p v).trans more)).trans (Vault.soundFree z k p v).symm

open Pack
theorem preserve (lab : Vault.Labels d) (h : Legal r s)
 (b t : Tree) (p₁ : Path (Vault.packedSeed lab r (s 0)) b) (v : D b = .yes) (more : Path b t) :
 Durable.read t = Vault.read b := by
 let p := keys r
 let table := packRows p r
 let c := s 0 ∘ p
 have b : Packed p r table := packed r
 have l : Legal table (fun i => s i ∘ p) := by
   intro i w e
   rcases lookup b (s i) with u|⟨x,y,u,v,f⟩
   · rw [u.2] at e; contradiction
   rw [v] at e; cases e
   exact preserves f (h i x u)
 have g := model c (distance c)
 have same : point c (distance c) = c := by
   funext i
   have := Pack.enough c i
   simp [point]; split <;> omega
 rw [same] at g


 exact retain (lab ∘ p) g l p₁ v t more
open GridMarks Grid LogProof
theorem persists (T : Tape.TM n) (p : Fin n) (x : List Bool) (a t : Tree)
 (e : Path (VaultSquare.seed T p x) a) (v : D a = .yes) (z : Path a t) :
 Durable.read t = Vault.read a ∧ Result T (Contract.input p (ReadoutH.frame x)) (Durable.read t) := by
 let A := plan (finish T) (src p) (ReadoutH.frame x)
 have g := preserve (labels A (marks (printer n))) (Matrix.legal (P A) (VaultSquare.initial A)) a t e v z
 exact ⟨g,g.symm ▸ VaultSquare.every T p x a e v⟩
#print axioms persists
end Durable
namespace Durable
open Bare Free LogProof VaultSquare
theorem unified {n : Nat} (T : Tape.TM n) (p : Fin n) (x y : List Bool) :
 let a := VaultSquare.seed T p x
 let R := Result T (Contract.input p (ReadoutH.frame x)) y
 (R ↔ ∃ i t, orbit a i = some t ∧ D t = .yes ∧ Durable.read t = y) ∧
 (R ↔ ∃ i t, LeftmostH.iter a i = some t ∧ D t = .yes ∧ Durable.read t = y) ∧
 (R ↔ ∃ t, Free.Path a t ∧ D t = .yes ∧ Durable.read t = y) ∧
 (R → ∀ t u, Free.Path a t → D t = .yes → Free.Path t u → Durable.read u = y) := by
 let a := VaultSquare.seed T p x
 let R := Result T (Contract.input p (ReadoutH.frame x)) y
 have h : R ↔ ∃ i t, orbit a i = some t ∧ D t = .yes ∧ Durable.read t = y := by
   constructor
   · intro g
     obtain ⟨i,t,e,d,v⟩ := (VaultSquare.all T p x y).1.mp g
     exact ⟨_,_,e,d,(persists T p x t t (path e) d (.nil _)).1.trans v⟩
   · rintro ⟨i,t,e,d,rfl⟩
     exact (persists T p x t t (path e) d (.nil _)).2
 refine ⟨h,?_,⟨?_,?_⟩,?_⟩
 · apply h.trans
   simp only [a,← and_assoc,LeftmostH.transfer]
 · intro g; obtain ⟨_,_,e,d,v⟩ := h.mp g; exact ⟨_,path e,d,v⟩
 · rintro ⟨t,e,d,rfl⟩; exact (persists T p x t t e d (.nil _)).2
 · intro g t u e d v
   exact Vault.uniqueResult (persists T p x t u e d v).2 g
#print axioms unified
#check unified
end Durable
