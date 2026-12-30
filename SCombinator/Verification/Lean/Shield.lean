import Spectrum
namespace Shield
open Bare Bare.Tree ReadoutH OutputGuard Free Cone
variable {a b u v t : Tree}
theorem fixed (p : Path S t) : t=S := by
 cases p with
 | nil => rfl
 | more e => cases e
theorem pair (p : Path (app (app S a) b) t) :
 ∃ x y, t = app (app S x) y ∧ Path a x ∧ Path b y := by
 rcases splitPath p with r|⟨_,h,_⟩
 · have e : Contract.chain S (args t []) = t := Contract.build t []
   generalize args t [] = l at e r
   simp only [args] at r
   cases r with
   | cons f r => cases r with
     | cons g r => cases r; exact ⟨_,_,e.symm,f,g⟩
 · cases h
theorem unary (p : Path (app S a) t) : ∃ x, t = app S x ∧ Path a x := by
 rcases splitPath p with r|⟨_,h,_⟩
 · have e : Contract.chain S (args t []) = t := Contract.build t []
   generalize args t [] = l at e r
   simp only [args] at r
   cases r with
   | cons f r => cases r; exact ⟨_,e.symm,f⟩
 · cases h
def tag (b : Bool) := if b then T else S
def note (b : Bool) (x : Tree) := app (app S (tag b)) x
def check : Tree → Option Bool
 | app (app S S) (app _ (app (app S (app _ _)) _)) => some false
 | app (app S (app S S)) (app _ (app (app S (app _ _)) _)) => some true
 | _ => none
theorem rigid (b : Bool) (p : Path (tag b) t) : t=tag b := by
 cases b
 · exact fixed p
 · obtain ⟨x,rfl,h⟩ := unary (a:=S) p
   rw [fixed h]; rfl
theorem good (b : Bool) (y k z : Tree) (p : Path (note b (hit y k z)) t) :
 check t = some b := by
 obtain ⟨a,x,rfl,h,g⟩ := pair p
 rw [rigid b h]
 obtain ⟨u,v,rfl,_,f⟩ := pair g
 obtain ⟨q,r,rfl,e,_⟩ := pair f
 cases q with
 | S => cases reflex e rfl
 | app => cases b <;> rfl
theorem bad (b : Bool) (y z : Tree) (p : Path (note b (miss y z)) t) :
 check t = none := by
 obtain ⟨a,x,rfl,h,g⟩ := pair p
 rw [rigid b h]
 obtain ⟨u,v,rfl,_,f⟩ := pair g
 obtain ⟨q,r,rfl,e,_⟩ := pair f
 rw [fixed e]; cases b <;> rfl
#print axioms good
#print axioms bad
def read (r : List Tree) := (r.flatMap (fun x => (check x).toList)).reverse
inductive Notes : List Tree → List Bool → Prop where
 | nil : Notes [] []
 | live {r w} (b y k z) : Notes r w → Notes (note b (hit y k z)::r) (w++[b])
 | skip {r w} (b y z) : Notes r w → Notes (note b (miss y z)::r) w
 | admin {r w} (a) : (∀ t, Path a t → check t = none) → Notes r w → Notes (a::r) w
theorem stable {r l w} (h : Notes r w) (g : Rel r l) : read l = w := by
 induction h generalizing l with
 | nil => cases g; rfl
 | live b y k z _ ih =>
   cases g with
   | cons p g => simpa [read,good b y k z p] using congrArg (fun x => x++[b]) (ih g)
 | skip b y z _ ih =>
   cases g with
   | cons p g => simpa [read,bad b y z p] using ih g
 | admin a e _ ih =>
   cases g with
   | cons p g => simpa [read,e _ p] using ih g
theorem collision (E : LogProof.Env) :
 ∃ a, LogProof.Ok a ∧ check (LogProof.put E a) = some false := by
 open Head45.Term in
   exact ⟨ap (ap S S) (ap S (ap (ap S (ap S S)) S)),
     .app .one (LogProof.single (.two .one)) (by simp),rfl⟩
theorem exactCollision (E : LogProof.Env) (b : Bool) :
 ∃ a, LogProof.Ok a ∧ LogProof.put E a = note b (hit S S S) := by
 let s₀ := Head45.Term.S
 let app₀ := Head45.Term.ap
 let t₀ := app₀ s₀ s₀
 let y := app₀ s₀ (app₀ t₀ s₀)
 let z := app₀ s₀ (app₀ (app₀ s₀ (app₀ s₀ t₀)) s₀)
 let u := app₀ y (app₀ (app₀ s₀ (app₀ y z)) z)
 have a : LogProof.Ok y := LogProof.single (.two .leaf)
 have d : LogProof.Ok z := LogProof.single (.two (LogProof.single .one))
 have g : LogProof.Ok u := LogProof.pair (.two .leaf)
   (LogProof.pair (.app a d (by simp [z,app₀,s₀])) d)
 cases b
 · exact ⟨app₀ t₀ u,LogProof.pair .leaf g,rfl⟩
 · exact ⟨app₀ (app₀ s₀ t₀) u,LogProof.pair .one g,rfl⟩
#print axioms exactCollision
#print axioms stable
#print axioms collision
-- Every closed normal tree can already be emitted by the coarse open grammar.
theorem triple (m n g b : Tree) : ∃ t, LeftmostH.Step (app (app (app m n) g) b) t := by
 induction m generalizing n g b with
 | S => exact ⟨_,.here _ _ _⟩
 | app x y ih _ =>
   obtain ⟨_,e⟩ := ih y n g
   exact ⟨_,.left _ e⟩
theorem normal (E : LogProof.Env) (x : Tree) (h : ∀ t, ¬ LeftmostH.Step x t) :
 ∃ a, LogProof.Ok a ∧ LogProof.put E a = x := by
 cases x with
 | S => exact ⟨.S,.leaf,rfl⟩
 | app a b =>
   obtain ⟨z,k,rfl⟩ := normal E b (fun t e => h _ (.right _ e))
   cases a with
   | S => exact ⟨.ap .S z,LogProof.single k,rfl⟩
   | app f g =>
     have u : ∀ t, ¬ LeftmostH.Step g t :=
       fun t e => h _ (.left _ (.right _ e))
     cases f with
     | S =>
       obtain ⟨v,q,rfl⟩ := normal E g u
       exact ⟨.ap (.ap .S v) z,LogProof.pair q k,rfl⟩
     | app m n =>
       obtain ⟨_,e⟩ := triple m n g (LogProof.put E z)
       exact (h _ e).elim
#print axioms normal
theorem barrier (E : LogProof.Env) (readBit : Tree → Option Bool)
 (neutral : ∀ a, LogProof.Ok a → readBit (LogProof.put E a) = none)
 (x : Tree) (b : Bool) (stableBit : ∀ t, Path x t → readBit t = some b) :
 ¬ ∃ t, Path x t ∧ ∀ u, ¬ LeftmostH.Step t u := by
 rintro ⟨t,p,h⟩
 obtain ⟨a,g,rfl⟩ := normal E t h
 have e := stableBit _ p
 rw [neutral _ g] at e
 contradiction
#print axioms barrier
end Shield
