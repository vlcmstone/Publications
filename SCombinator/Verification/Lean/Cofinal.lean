import BinaryLift
import BeaconOnce
import PostBridge

namespace PersistentCone
open Bare Bare.Tree OutputGuard Free Contract LogProof SizeH Beacon Interfaces BareEvent

/-- Only reachability of each descendant by an eventual branch element is needed. -/
def Cofinal {α : Type} (P : α → α → Prop) (u : α) (f : Nat → α) :=
  ∀ v, P u v → ∃ j, P v (f j)

theorem tailHit {α β : Type} {P : α → α → Prop} {u : α} {f : Nat → α}
    {O : α → Prop} {read : α → β} {y : β}
    (trans : ∀ {a b c}, P a b → P b c → P a c)
    (chain : ∀ i j, i ≤ j → P (f i) (f j))
    (cof : Cofinal P u f)
    (stay : ∀ a b, P u a → O a → P a b → O b ∧ read b = read a)
    (hit : ∃ v, P u v ∧ O v ∧ read v = y) :
    ∃ j, ∀ k, j ≤ k → O (f k) ∧ read (f k) = y := by
  obtain ⟨v,p,a,r⟩ := hit
  obtain ⟨j,h⟩ := cof _ p
  refine ⟨j,fun k t => ?_⟩
  obtain ⟨g,e⟩ := stay v _ p a (trans h (chain _ _ t))
  exact ⟨g,e.trans r⟩

theorem eventual {u : Tree} {R : List Bool → Prop} (h : Cert u R) (y : List Bool)
    (f : Nat → Tree) (start : f 0 = u) (chain : ∀ i, Path (f i) (f (i+1)))
    (cof : Cofinal Path u f) :
    R y ↔ ∃ j, ∀ k, j ≤ k → On (f k) ∧ Interfaces.stream (f k) = y := by
  simp only [← exactRead]
  constructor
  · intro r
    obtain ⟨i,t,e,_,v,w,_⟩ := (h.1 _ r).event
    exact tailHit (P:=Path) (u:=u) (fun a b => a.trans b)
      (fun _ _ g => span chain g) cof
      (fun _ _ p a q => ⟨(persist h p a q).1,(persist h p a q).2.1⟩) ⟨t,path e,v,w⟩
  · rintro ⟨j,z⟩
    obtain ⟨a,r⟩ := z j (Nat.le_refl j)
    have p := span chain (Nat.zero_le j)
    rw [start] at p
    rw [← r]
    exact (persist h p a (.nil _)).2.2

theorem shell {p r : Tree} {R : List Bool → Prop}
    (src : BinaryLift.Source (BinaryShell.core p r) R) (y : List Bool)
    (f : Nat → Tree) (start : f 0 = BinaryShell.seed p r)
    (chain : ∀ i, Path (f i) (f (i+1))) (cof : Cofinal Path (BinaryShell.seed p r) f) :
    R y ↔ ∃ j, ∀ k, j ≤ k → On (f k) ∧ Interfaces.stream (f k) = y :=
  eventual (BinaryLift.cert (BinaryLift.lift src)) y f start chain cof

theorem transfer {n : Nat} (M : PostBridge.P n) (q : Fin n) (x y : List Bool) :
 let T := PostBridge.compile M
 let p := PostBridge.base q
 let u := Beacon.seed T p x
 let R := PostBridge.Graph M q x
 (SizeH.nodes u = ExactTree.count T p x + 24 ∧
 (R y ↔ ∃ i t, orbit u i = some t ∧ PersistentEmulation.accept t ∧ Interfaces.stream t = y) ∧
 (R y ↔ ∃ i t, LeftmostH.iter u i = some t ∧ PersistentEmulation.accept t ∧ Interfaces.stream t = y) ∧
 (R y ↔ ∃ t, Path u t ∧ PersistentEmulation.accept t ∧ Interfaces.stream t = y) ∧
 (∀ t z, Path u t → PersistentEmulation.accept t → Path t z →
   PersistentEmulation.accept z ∧ Interfaces.stream z = Interfaces.stream t ∧ R (Interfaces.stream t)) ∧
 (∀ f : Nat → Tree, f 0 = u → Fair f →
   (R y ↔ ∃ j, ∀ k, j ≤ k → PersistentEmulation.accept (f k) ∧ Interfaces.stream (f k) = y)) ∧
 (R y ↔ ∃ j, ∀ k, j ≤ k → PersistentEmulation.accept (Beacon.rounds u k) ∧ Interfaces.stream (Beacon.rounds u k) = y) ∧
 (R y → ∃ i t, orbit u i = some t ∧ D t = .yes ∧ PersistentEmulation.accept t ∧ Interfaces.stream t = y ∧
  (∀ j, j<i → ∀ v, orbit u j = some v → ¬ PersistentEmulation.accept v ∧ fast v ≠ true)) ∧
 (∀ i, ¬ PersistentEmulation.accept (BeaconInner.rounds u i) ∧ Inner.pi (BeaconInner.rounds u i) ≠ none) ∧
 (∃ f : Nat → Tree, f 0 = u ∧ ∀ i, LeftmostH.Step (f i) (f (i+1)) ∧ ¬ PersistentEmulation.accept (f i))) ∧
 (∀ t, visits t = nodes t ∧ Interfaces.scan t = 1+36*depth t ∧ Interfaces.scan t ≤ 18*nodes t ∧
   22*(Durable.read t).length + 1 ≤ nodes t) ∧
 ((∀ a, Path u a → (flat a ↔ fast a = true) ∧ (flat a → On a)) ∧
 (∀ a b c, Path u a → flat a → H a = some b → Path b c → ¬ flat c) ∧
 (R y ↔ ∃ i t, orbit u i = some t ∧ LeftmostH.iter u i = some t ∧
   flat t ∧ On t ∧ Interfaces.stream t = y ∧
   (∀ j, j<i → ∀ v, (orbit u j = some v ∨ LeftmostH.iter u j = some v) → ¬ On v) ∧
   (∀ j v, (orbit u j = some v ∨ LeftmostH.iter u j = some v) → flat v → i=j ∧ t=v))) := by
  dsimp only
  simp only [PostBridge.bridge]
  exact BeaconOnce.single (PostBridge.compile M) (PostBridge.base q) x y
#print axioms tailHit
#print axioms eventual
#print axioms shell
#print axioms transfer
end PersistentCone
