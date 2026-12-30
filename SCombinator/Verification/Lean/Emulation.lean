import Interfaces
namespace Interfaces
open Bare Bare.Tree LogProof SizeH OutputGuard Free BareEvent
theorem emulation {n : Nat} (T : Tape.TM n) (p : Fin n) (x y : List Bool) :
 let u := VaultSquare.seed T p x
 let R := Result T (Contract.input p (ReadoutH.frame x)) y
 ((2*(Nat.sqrt (2*x.length)+2))^3 ≤ nodes u ∧
  nodes u ≤ 2196*(VaultSquare.width n x)^3 + 36*VaultSquare.width n x) ∧
 (R ↔ ∃ i t, orbit u i = some t ∧ fast t = true ∧ stream t = y) ∧
 (R ↔ ∃ i t, LeftmostH.iter u i = some t ∧ fast t = true ∧ stream t = y) ∧
 (R ↔ ∃ t, Path u t ∧ fast t = true ∧ stream t = y) ∧
 (∀ t, Path u t → fast t = true →
   Result T (Contract.input p (ReadoutH.frame x)) (stream t) ∧
   ∀ v, Path t v → stream v = stream t) ∧
 (∀ t, Path u t → (flat t ↔ fast t = true) ∧ (fast t = true ↔ D t = .yes)) ∧
 (∀ i j a b, orbit u i = some a → fast a = true →
   LeftmostH.iter u j = some b → fast b = true → i=j ∧ a=b) ∧
 (∃ t, Miss u t ∧ ∀ z, Path t z → D z ≠ .yes) ∧
 (∀ t, visits t = nodes t ∧ scan t = 1+36*depth t ∧ scan t ≤ 18*nodes t ∧
 22*(stream t).length + 1 ≤ nodes t) := by
 dsimp only
 simp only [event,← exactRead]
 obtain ⟨a,b,c,_,d⟩ := BareEvent.contract T p x y
 refine ⟨VaultSquare.size T p x,a,b,c,?_,d,fun _ _ _ _ e g h k =>
   Once.sameTime e g h k,(VaultSquare.combined T p x y).2.2.2.2.2,costs⟩
 intro t e g
 have w := BareEvent.contract T p x (Durable.read t)
 have z := w.2.2.1.mpr ⟨t,e,g,rfl⟩
 exact ⟨z,fun v => w.2.2.2.1 z t v e g⟩
#print axioms emulation
end Interfaces
