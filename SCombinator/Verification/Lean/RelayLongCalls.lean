import RelayTwentieth

/- Exact open computations at the only long call sites. In C only
   offsets zero through two are needed. Offsets three and four are
   checked too, as are both offsets preceding the last common birth. -/
namespace Relay.Intact
open Bare Bare.Tree Free Contract Fresh Table
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {v : Env} {l : List Tree} {j : Nat}

theorem bopPaint (i : j<5 ∨ j=11) : lineage rule3 j=some rule3.output := by
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=11 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem cPaint (i : j<5 ∨ j=10) : lineage rule4 j=some rule4.output := by
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=10 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem bop (e : orbit (erase v rule3.input) rule3.steps=some (chain (erase v rule3.output) l)) :
    Bounds (erase v rule3.input) (erase v rule3.output) l rule3.steps := by
  intro i _
  change 25≤i+19 ∨ _ ∨ (25=i+20 ∧ _)
  by_cases k : i<5
  · exact .inr (.inl (coloured (bopPaint (.inl k)) (by change i≤25;omega) e))
  by_cases k' : i=5
  · subst i
    exact .inr (.inr ⟨rfl,coloured (bopPaint (.inr rfl)) (by decide) e⟩)
  exact .inl (by omega)

theorem cLong (e : orbit (erase v rule4.input) rule4.steps=some (chain (erase v rule4.output) l)) :
    Bounds (erase v rule4.input) (erase v rule4.output) l rule4.steps := by
  intro i _
  by_cases k : i<5
  · exact .inr (.inl (coloured (cPaint (.inl k)) (by change i≤22;omega) e))
  exact .inl (by change 22≤i+19;omega)

def Within (rule : Rule) :=
  ∀ (v : Env) (l : List Tree), orbit (erase v rule.input) rule.steps=some (chain (erase v rule.output) l) →
    Bounds (erase v rule.input) (erase v rule.output) l rule.steps

theorem small {rule : Rule} (n : rule.steps≤19) : Within rule :=
  fun _ _ _ _ _ => .inl (by omega)

theorem all : ∀ rule ∈ rules, Within rule := by
  intro rule h
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact fun _ _ e => bop e | exact fun _ _ e => cLong e | exact small (by decide)

#print axioms Relay.Intact.bopPaint
#print axioms Relay.Intact.cPaint
#print axioms Relay.Intact.bop
#print axioms Relay.Intact.cLong
#print axioms Relay.Intact.all
end Relay.Intact
