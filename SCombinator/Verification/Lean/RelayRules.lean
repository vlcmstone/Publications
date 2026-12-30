import RelayKernel

namespace Relay.Table
open Relay
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
local infixl:71 " ⊛ " => Form.pair []
def a : Form := .atom
def x : Form := .hole .x
def y : Form := .hole .y
def z : Form := .hole .z
def p : Form := .hole .p
def q : Form := .hole .q
def h : Form := .hole .h
def Q : Form := .hole .Q
def k : Form := .hole .k
def U (u : Form) := a ⊛ u
def twice (u : Form) := U (U u)
def delta (u : Form) := U (twice u)
def T := U a
def F := T ⊛ a
def W := delta a
def A := a ⊛ F ⊛ T
def ins (u : Form) (vs : List Form) := vs.foldr (fun b r => twice r ⊛ b) u
def body := a ⊛ (a ⊛ T ⊛ a) ⊛ a
def Bop := ins body [W]
def C := ins body [U F]
def t (u : Form) := T ⊛ u
def s (u : Form) := U (t u)
def d (u : Form) := U (W ⊛ u)
def e (u : Form) := U (a ⊛ F ⊛ u)
def cell (b u : Form) := delta b ⊛ t (U u)
def view (b u : Form) := u ⊛ (t (U b) ⊛ u)
def plain (b u : Form) := t (U b) ⊛ t u
def rho (b u : Form) := a ⊛ (s b ⊛ d a) ⊛ d u
def cap (b : Form) := d a ⊛ U (s b ⊛ d a)
def save (b : Form) := a ⊛ U T ⊛ twice (ins b [T])
def Y (b u : Form) := save b ⊛ s u
def K (b u : Form) := W ⊛ twice b ⊛ s u
def bridge (b u : Form) := s b ⊛ t u
def ret (b u : Form) := s b ⊛ u
def line (b u v : Form) := ins b [a,save v,T,a,W ⊛ twice u]
def label (b : Bool) := U (a ⊛ (a ⊛ (bif b then U T else a) ⊛ a) ⊛ a)

/- Exact dropped suffix length is the fourth field. The first 40 indices
   follow Relay.js. Four additional, schematic cases cover the split, both
   probe letters and the universal F relay, independently of probe width. -/
def rule0 : Rule := ⟨ins A [t (U p)] ⊛ t x, A ⊛ plain p x, 2, 1, .call⟩
theorem ok0 : RuleValid rule0 := rfl
def rule1 : Rule := ⟨ins k [a,T,delta h] ⊛ x, k ⊛ cell h x, 6, 3, .call⟩
theorem ok1 : RuleValid rule1 := rfl
def rule2 : Rule := ⟨A ⊛ x, x ⊛ t x, 3, 1, .call⟩
theorem ok2 : RuleValid rule2 := rfl
def rule3 : Rule := ⟨Bop ⊛ x, x ⊛ d x, 25, 10, .call⟩
theorem ok3 : RuleValid rule3 := rfl
def rule4 : Rule := ⟨C ⊛ x, x ⊛ e x, 22, 11, .call⟩
theorem ok4 : RuleValid rule4 := rfl
def rule5 : Rule := ⟨cell h x ⊛ y, h ⊛ view x y, 3, 1, .call⟩
theorem ok5 : RuleValid rule5 := rfl
def rule6 : Rule := ⟨plain x y ⊛ t z, x ⊛ t z, 7, 3, .call⟩
theorem ok6 : RuleValid rule6 := rfl
def rule7 : Rule := ⟨plain x y ⊛ d z, y ⊛ d z, 9, 4, .call⟩
theorem ok7 : RuleValid rule7 := rfl
def rule8 : Rule := ⟨plain x y ⊛ e z, y ⊛ e z, 8, 4, .call⟩
theorem ok8 : RuleValid rule8 := rfl
def rule9 : Rule := ⟨view x (t y) ⊛ t z, x ⊛ t z, 9, 4, .call⟩
theorem ok9 : RuleValid rule9 := rfl
def rule10 : Rule := ⟨view x (t y) ⊛ rho p z, x ⊛ rho p z, 11, 6, .call⟩
theorem ok10 : RuleValid rule10 := rfl
def rule11 : Rule := ⟨view x (t y) ⊛ d z, y ⊛ d z, 11, 5, .call⟩
theorem ok11 : RuleValid rule11 := rfl
def rule12 : Rule := ⟨view x (t y) ⊛ e z, y ⊛ e z, 10, 5, .call⟩
theorem ok12 : RuleValid rule12 := rfl
def rule13 : Rule := ⟨view x (d y) ⊛ t z, y ⊛ t z, 7, 3, .call⟩
theorem ok13 : RuleValid rule13 := rfl
def rule14 : Rule := ⟨view x (d y) ⊛ rho p z, y ⊛ rho p z, 9, 5, .call⟩
theorem ok14 : RuleValid rule14 := rfl
def rule15 : Rule := ⟨view x (d y) ⊛ d z, x ⊛ d z, 18, 8, .call⟩
theorem ok15 : RuleValid rule15 := rfl
def rule16 : Rule := ⟨view x (d y) ⊛ e z, x ⊛ e z, 17, 8, .call⟩
theorem ok16 : RuleValid rule16 := rfl
def rule17 : Rule := ⟨view x (e y) ⊛ t z, y ⊛ t z, 6, 3, .call⟩
theorem ok17 : RuleValid rule17 := rfl
def rule18 : Rule := ⟨view x (e y) ⊛ rho p z, y ⊛ rho p z, 8, 5, .call⟩
theorem ok18 : RuleValid rule18 := rfl
def rule19 : Rule := ⟨view x (e y) ⊛ d z, y ⊛ d z, 15, 7, .call⟩
theorem ok19 : RuleValid rule19 := rfl
def rule20 : Rule := ⟨view x (e y) ⊛ e z, y ⊛ e z, 13, 7, .call⟩
theorem ok20 : RuleValid rule20 := rfl
def rule21 : Rule := ⟨Y q x ⊛ d z, x ⊛ d z, 12, 5, .call⟩
theorem ok21 : RuleValid rule21 := rfl
def rule22 : Rule := ⟨Y q x ⊛ e z, x ⊛ e z, 11, 5, .call⟩
theorem ok22 : RuleValid rule22 := rfl
def rule23 : Rule := ⟨K h y ⊛ d z, y ⊛ d z, 12, 5, .call⟩
theorem ok23 : RuleValid rule23 := rfl
def rule24 : Rule := ⟨K h y ⊛ e z, y ⊛ e z, 11, 5, .call⟩
theorem ok24 : RuleValid rule24 := rfl
def rule25 : Rule := ⟨ret y (t x) ⊛ t z, y ⊛ t z, 9, 4, .call⟩
theorem ok25 : RuleValid rule25 := rfl
def rule26 : Rule := ⟨ret y (t x) ⊛ d z, y ⊛ d z, 8, 4, .call⟩
theorem ok26 : RuleValid rule26 := rfl
def rule27 : Rule := ⟨ret y (t x) ⊛ e z, y ⊛ e z, 7, 4, .call⟩
theorem ok27 : RuleValid rule27 := rfl
def rule28 : Rule := ⟨ret y (rho p x) ⊛ t z, p ⊛ t z, 16, 8, .call⟩
theorem ok28 : RuleValid rule28 := rfl
def rule29 : Rule := ⟨ret y (rho p x) ⊛ d z, y ⊛ d z, 8, 4, .call⟩
theorem ok29 : RuleValid rule29 := rfl
def rule30 : Rule := ⟨ret y (rho p x) ⊛ e z, y ⊛ e z, 7, 4, .call⟩
theorem ok30 : RuleValid rule30 := rfl
def rule31 : Rule := ⟨line Q h q ⊛ t x, Q ⊛ K h (Y q x), 10, 5, .call⟩
theorem ok31 : RuleValid rule31 := rfl
def rule32 : Rule := ⟨cap p ⊛ d x, x ⊛ rho p x, 14, 6, .call⟩
theorem ok32 : RuleValid rule32 := rfl
def rule33 : Rule := ⟨K h y ⊛ t z, h ⊛ ret y (t z), 11, 4, .call⟩
theorem ok33 : RuleValid rule33 := rfl
def rule34 : Rule := ⟨K h y ⊛ rho p z, h ⊛ ret y (rho p z), 13, 6, .call⟩
theorem ok34 : RuleValid rule34 := rfl
def rule35 : Rule := ⟨Y q x ⊛ t z, q ⊛ t (bridge x z), 13, 5, .call⟩
theorem ok35 : RuleValid rule35 := rfl
def rule36 : Rule := ⟨a ⊛ h ⊛ label false ⊛ x, h ⊛ x ⊛ (label false ⊛ x), 1, 0, .note⟩
theorem ok36 : RuleValid rule36 := rfl
def rule37 : Rule := ⟨a ⊛ h ⊛ label true ⊛ x, h ⊛ x ⊛ (label true ⊛ x), 1, 0, .note⟩
theorem ok37 : RuleValid rule37 := rfl
def rule38 : Rule := ⟨bridge x z ⊛ d y, x ⊛ d y, 8, 4, .call⟩
theorem ok38 : RuleValid rule38 := rfl
def rule39 : Rule := ⟨bridge x z ⊛ e y, x ⊛ e y, 7, 4, .call⟩
theorem ok39 : RuleValid rule39 := rfl
def rule40 : Rule := ⟨a ⊛ h ⊛ k ⊛ x, h ⊛ x ⊛ (k ⊛ x), 1, 0, .split⟩
theorem ok40 : RuleValid rule40 := rfl
def rule41 : Rule := ⟨a ⊛ k ⊛ T ⊛ x, k ⊛ x, 1, 1, .call⟩
theorem ok41 : RuleValid rule41 := rfl
def rule42 : Rule := ⟨twice k ⊛ F ⊛ x, k ⊛ (F ⊛ x), 2, 1, .call⟩
theorem ok42 : RuleValid rule42 := rfl
def rule43 : Rule := ⟨F ⊛ x ⊛ y, x ⊛ y, 2, 1, .call⟩
theorem ok43 : RuleValid rule43 := rfl

def rules := [rule0,rule1,rule2,rule3,rule4,rule5,rule6,rule7,rule8,rule9,rule10,rule11,rule12,rule13,rule14,rule15,rule16,rule17,rule18,rule19,rule20,rule21,rule22,rule23,rule24,rule25,rule26,rule27,rule28,rule29,rule30,rule31,rule32,rule33,rule34,rule35,rule36,rule37,rule38,rule39,rule40,rule41,rule42,rule43]
theorem count : rules.length = 44 := rfl
theorem all : ∀ b ∈ rules, RuleValid b := by
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false]
  intro b g
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5
  · exact ok6
  · exact ok7
  · exact ok8
  · exact ok9
  · exact ok10
  · exact ok11
  · exact ok12
  · exact ok13
  · exact ok14
  · exact ok15
  · exact ok16
  · exact ok17
  · exact ok18
  · exact ok19
  · exact ok20
  · exact ok21
  · exact ok22
  · exact ok23
  · exact ok24
  · exact ok25
  · exact ok26
  · exact ok27
  · exact ok28
  · exact ok29
  · exact ok30
  · exact ok31
  · exact ok32
  · exact ok33
  · exact ok34
  · exact ok35
  · exact ok36
  · exact ok37
  · exact ok38
  · exact ok39
  · exact ok40
  · exact ok41
  · exact ok42
  · exact ok43

def ancestry (r : Rule) : Option (List Nat) := do
  let (f,_) ← play r.steps 1 (mark r.input)
  let t ← takePrefix r.extra f
  return birth t

theorem longCalls :
    ancestry rule3 = some [12,5,4,3,2,1,0] ∧
    ancestry rule4 = some [11,5,4,3,2,1,0] := ⟨rfl,rfl⟩

end Relay.Table
#print axioms Relay.Table.count
#print axioms Relay.Table.all
#print axioms Relay.Table.longCalls
