import Robust
namespace Activation
open Robust Robust.Tree
local infixl:65 " ⬝ₛ " => Tree.ap
inductive Step : Tree → Tree → Prop where
 | root (a b c) : Step (s ⬝ₛ a ⬝ₛ b ⬝ₛ c) (a ⬝ₛ c ⬝ₛ (b ⬝ₛ c))
 | l {x y} (z) : Step x y → Step (x ⬝ₛ z) (y ⬝ₛ z)
 | r {x y} (z) : Step x y → Step (z ⬝ₛ x) (z ⬝ₛ y)
inductive Steps : Nat → Tree → Tree → Prop where
 | stop (x) : Steps 0 x x
 | more {n x y z} : Step x y → Steps n y z → Steps (n+1) x z
def O := ap s
def t := ap T
def sx (x : Tree) := O (t x)
def ins (q : Tree) := O (O q) ⬝ₛ T
def save (q : Tree) := s ⬝ₛ O T ⬝ₛ O (O (ins q))
def Y (q x : Tree) := save q ⬝ₛ sx x
def U (q x : Tree) := O (O (ins q)) ⬝ₛ sx x
def B (q x : Tree) := sx x ⬝ₛ U q x
def A (q x : Tree) := sx x ⬝ₛ B q x
theorem speculative (q x : Tree) :
    Steps 7 (Y q x)
     (O (B q x) ⬝ₛ (q ⬝ₛ t (A q x) ⬝ₛ (A q x ⬝ₛ t (A q x)) ⬝ₛ (B q x ⬝ₛ A q x))) := by
  refine .more (.root _ _ _) ?_
  refine .more (.root _ _ _) ?_
  refine .more (.root _ _ _) ?_
  refine .more (.r _ (.root _ _ _)) ?_
  refine .more (.r _ (.root _ _ _)) ?_
  refine .more (.r _ (.l _ (.root _ _ _))) ?_
  exact .more (.r _ (.l _ (.root _ _ _))) (.stop _)

def r1 := s ⬝ₛ T ⬝ₛ T
def r2 := s ⬝ₛ r1 ⬝ₛ s
def gen := s ⬝ₛ r2 ⬝ₛ s
def finish (marker : Tree) := s ⬝ₛ gen ⬝ₛ marker
theorem five (z : Tree) :
    Steps 2 (gen ⬝ₛ z) (r1 ⬝ₛ z ⬝ₛ O z ⬝ₛ O z) :=
  .more (.root _ _ _) (.more (.l _ (.root _ _ _)) (.stop _))
theorem cold (m : Tree) (h : normal m = true) : normal (finish m) = true := by
  change (true && true && normal m) = true
  simp [h]
theorem activate (m z : Tree) : Step (finish m ⬝ₛ z) (gen ⬝ₛ z ⬝ₛ (m ⬝ₛ z)) := .root _ _ _
theorem distinguish (q x v : Tree) : B q x ≠ t v := by
  simp [B,sx,t,O,T]
#print axioms speculative
#print axioms five
#print axioms cold
#print axioms activate
#print axioms distinguish
end Activation
