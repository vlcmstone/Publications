import RelayFibre

/- Parallel diamond adapted to the actual tree, contextual step and path,
   following StrideHIndependent/Shared/SJoin. No parallel assumption on executions. -/
namespace Relay.Diamond
open Bare Bare.Tree LeftmostH Free
local infixl:70 " •ₛ " => Bare.Tree.app
inductive Par : Tree → Tree → Prop where
 | leaf : Par S S
 | node {a b c d} : Par a c → Par b d → Par (a •ₛ b) (c •ₛ d)
 | fire {a b x c d y} : Par a c → Par b d → Par x y →
    Par (S •ₛ a •ₛ b •ₛ x) (c •ₛ y •ₛ (d •ₛ y))
inductive Star (R : Tree → Tree → Prop) : Tree → Tree → Prop where
 | nil (a) : Star R a a
 | cons {a b c} : R a b → Star R b c → Star R a c

variable {a b c d : Tree} {R : Tree → Tree → Prop}
theorem refl (a : Tree) : Par a a := by
 induction a with
 | S => exact .leaf
 | app _ _ l r => exact .node l r
theorem embed (h : Step a b) : Par a b := by
 induction h with
 | here => exact .fire (refl _) (refl _) (refl _)
 | left _ _ ih => exact .node ih (refl _)
 | right _ _ ih => exact .node (refl _) ih
theorem fromPath (h : Path a b) : Star Par a b := by
 induction h with
 | nil => exact .nil _
 | more f _ ih => exact .cons (embed f) ih
theorem serial (h : Par a b) : Path a b := by
 induction h with
 | leaf => exact .nil _
 | node _ _ i j => exact i.pair j
 | fire _ _ _ i j k =>
   exact (((Path.pair (.nil S) i).pair j).pair k).trans (.more (.here _ _ _) (.nil _))
theorem split2 {f g} (h : Par (S •ₛ f •ₛ g) a) :
 ∃ u v, a = S •ₛ u •ₛ v ∧ Par f u ∧ Par g v := by
 cases h with | node h r =>
  cases h with | node h l =>
   cases h
   exact ⟨_,_,rfl,l,r⟩
theorem diamond (h : Par a b) (k : Par a c) : ∃ t, Par b t ∧ Par c t := by
 induction h generalizing c with
 | leaf => cases k; exact ⟨_,.leaf,.leaf⟩
 | node l r il ir =>
   cases k with
   | node u v =>
     obtain ⟨_,i,j⟩ := il u
     obtain ⟨_,p,q⟩ := ir v
     exact ⟨_,.node i p,.node j q⟩
   | fire u v w =>
     obtain ⟨_,_,rfl,_,_⟩ := split2 l
     obtain ⟨_,i,j⟩ := il (.node (.node .leaf u) v)
     obtain ⟨_,_,rfl,lf,lg⟩ := split2 i
     obtain ⟨_,_,e,rf,rg⟩ := split2 j
     cases e
     obtain ⟨_,p,q⟩ := ir w
     exact ⟨_,.fire lf lg p,.node (.node rf q) (.node rg q)⟩
 | fire _ _ _ il ir ix =>
   cases k with
   | node u v =>
     obtain ⟨_,_,rfl,f,g⟩ := split2 u
     obtain ⟨_,i,j⟩ := il f
     obtain ⟨_,p,q⟩ := ir g
     obtain ⟨_,x,y⟩ := ix v
     exact ⟨_,.node (.node i x) (.node p x),.fire j q y⟩
   | fire u v w =>
     obtain ⟨_,i,j⟩ := il u
     obtain ⟨_,p,q⟩ := ir v
     obtain ⟨_,x,y⟩ := ix w
     exact ⟨_,.node (.node i x) (.node p x),.node (.node j y) (.node q y)⟩
theorem strip (h : Star Par a b) (e : Par a c) : ∃ t, Par b t ∧ Star Par c t := by
 induction h generalizing c with
 | nil => exact ⟨_,e,.nil _⟩
 | cons f _ ih =>
   obtain ⟨_,i,j⟩ := diamond f e
   obtain ⟨_,p,q⟩ := ih i
   exact ⟨_,p,.cons j q⟩
theorem join (h : Star Par a b) (k : Star Par a c) : ∃ t, Star Par b t ∧ Star Par c t := by
 induction h generalizing c with
 | nil => exact ⟨_,k,.nil _⟩
 | cons f _ ih =>
   obtain ⟨_,i,j⟩ := strip k f
   obtain ⟨_,p,q⟩ := ih j
   exact ⟨_,p,.cons i q⟩
theorem back (h : Star Par a b) : Path a b := by
 induction h with
 | nil => exact .nil _
 | cons e _ ih => exact (serial e).trans ih
theorem confluence (h : Path a b) (k : Path a c) :
 ∃ t, Path b t ∧ Path c t := by
 obtain ⟨_,p,q⟩ := join (fromPath h) (fromPath k)
 exact ⟨_,back p,back q⟩

#print axioms Relay.Diamond.diamond
#print axioms Relay.Diamond.confluence
end Relay.Diamond
