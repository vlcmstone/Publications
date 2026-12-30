import Mathlib.Computability.TuringMachine.ToPartrec
/- The standard boundary is kept separate from the Init/Std proof graph.
   In particular the initial label of TM2 depends on the code. -/
namespace StandardBridge
open Turing Turing.ToPartrec Turing.PartrecToTM2
set_option maxHeartbeats 1500000
abbrev Alphabet (_ : K') := Γ'
abbrev Store := Option Γ'
abbrev Machine := Λ' → TM2.Stmt Alphabet Λ' Store
def program : Machine := tr
abbrev first (c : Code) : Inhabited Λ' := ⟨trNormal c .halt⟩
def numeral (x : ℕ) := trList [x]
def parse : List Γ' → Num
 | .bit0::l => (parse l).bit0
 | .bit1::l => (parse l).bit1
 | _ => 0
theorem pos (x : PosNum) : parse (trPosNum x ++ [.cons]) = Num.pos x := by
  induction x with
  | one => rfl
  | bit0 x h => rw [trPosNum,List.cons_append,parse,h]; rfl
  | bit1 x h => rw [trPosNum,List.cons_append,parse,h]; rfl
theorem recover (x : ℕ) : (parse (numeral x) : ℕ) = x := by
  have inv (n : Num) : parse (trNum n ++ [.cons]) = n := by
    cases n with
    | zero => rfl
    | pos p => exact pos p
  change (parse (trNum (x : Num) ++ [.cons]) : ℕ) = x
  rw [inv,Num.to_of_nat]
theorem unique : Function.Injective numeral := by
  intro x y e
  exact (recover x).symm.trans ((congrArg (fun z => (parse z : ℕ)) e).trans (recover y))

def Codes (f : ℕ →. ℕ) (c : Code) : Prop :=
  ∀ x, c.eval [x] = Part.map (fun y => [y]) (f x)
theorem realize {f : ℕ →. ℕ} (h : Partrec f) : ∃ c, Codes f c := by
  obtain ⟨c,g⟩ := Code.exists_code (Nat.Partrec'.part_iff₁.mpr h)
  exact ⟨c,fun x => g ⟨[x],rfl⟩⟩

noncomputable section
def eval2 (c : Code) (x : ℕ) :=
  letI : Inhabited Λ' := first c
  TM2.eval program .main (numeral x)
theorem correctInit (c : Code) (x : ℕ) :
    letI : Inhabited Λ' := first c
    (TM2.init K'.main (numeral x) : TM2.Cfg Alphabet Λ' Store) =
    PartrecToTM2.init c [x] := by
  have g : Function.update (fun _ : K' => ([] : List Γ')) .main (numeral x) =
      K'.elim (numeral x) [] [] [] := by
    funext k
    cases k <;> rfl
  unfold TM2.init PartrecToTM2.init
  congr 1
theorem finite2 (c : Code) :
    letI : Inhabited Λ' := first c
    TM2.Supports program (codeSupp c .halt) := tr_supports c .halt

theorem standard {f : ℕ →. ℕ} {c : Code} (h : Codes f c) (x : ℕ) :
    eval2 c x = Part.map numeral (f x) := by
  let : Inhabited Λ' := first c
  have a : (TM2.init K'.main (numeral x) : TM2.Cfg Alphabet Λ' Store) =
    PartrecToTM2.init c [x] := correctInit c x
  change Part.map (fun t : TM2.Cfg Alphabet Λ' Store => t.stk K'.main)
    (StateTransition.eval (TM2.step program) (TM2.init K'.main (numeral x))) = _
  rw [a]
  have b : StateTransition.eval (TM2.step program) (PartrecToTM2.init c [x]) =
      Part.map PartrecToTM2.halt (c.eval [x]) := tr_eval c [x]
  rw [b,h,Part.map_map]
  exact Part.map_map (fun t : TM2.Cfg Alphabet Λ' Store => t.stk K'.main)
    (fun y => PartrecToTM2.halt [y]) (f x)
theorem full {f : ℕ →. ℕ} (h : Partrec f) :
    ∃ c, Codes f c ∧ ∀ x, ((eval2 c x).Dom ↔ (f x).Dom) ∧
       ∀ y, numeral y ∈ eval2 c x ↔ y ∈ f x := by
  obtain ⟨c,g⟩ := realize h
  refine ⟨c,g,fun x => ?_⟩
  rw [standard g]
  refine ⟨Iff.rfl,fun y => ?_⟩
  rw [Part.mem_map_iff]
  constructor
  · rintro ⟨z,k,e⟩
    exact unique e ▸ k
  · intro l
    exact ⟨y,l,rfl⟩
end
#print axioms recover
#print axioms unique
#print axioms realize
#print axioms finite2
#print axioms standard
#print axioms full
end StandardBridge
