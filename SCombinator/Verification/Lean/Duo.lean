import Tiny
namespace Duo
open Head45 Head45.Term Return47 Routes60 Reflection Multi Active
def table : Nat → Bits
 | 0 => [true,true]
 | 2 | 3 => [false]
 | _ => []
def weight (i : Nat) := if i=0 then 2 else 1
theorem cert : Budget 5 table weight := by
  constructor
  · intro i _; unfold weight; split <;> decide
  · intro h j u v
    have r : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 := by omega
    have t : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
    rcases r with r|r|r|r|r <;> rcases t with t|t|t|t|t <;> subst h <;> subst j <;> decide
theorem branches : step 5 table (2,[0]) = (4,[2,3]) := rfl
theorem noUnit : ¬ Budget 5 table Dynamic.unit := by
  intro b
  have t : 2 ≤ 1 := b.bound 0 2 (by decide) (by decide)
  omega
theorem allA (w : Bits) (r : W) :
    Hit Serial (target 1) (plug (Tiny.seedT 3 Dynamic.table Dynamic.unit 0 w) r) ↔
      Strict.stops Strict.A (0,w) := Tiny.output Dynamic.cert (by decide) w r
theorem allD (w : Bits) (r : W) :
    Hit Serial (target 1) (plug (Tiny.seedT 5 table weight 0 w) r) ↔
      Strict.stops (Strict.source table 5) (0,w) := Tiny.output cert (by decide) w r
#print axioms allA
#print axioms allD
#print axioms noUnit
end Duo
