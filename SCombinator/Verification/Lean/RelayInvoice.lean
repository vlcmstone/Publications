import RelayBank

/- Total inverse on a candidate term. Only the comparison with the full
   original S syntax licenses its use. A failed parse defaults to A. -/
namespace Relay.Invoice
open Bare Bare.Tree Input Drive Rows Bank
open Blocks (Version)
open Machine (Eval)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
inductive Instr where
  | left | right | peek | add (cmd letter : Instr)
def render : Instr → Tree
  | .left => A
  | .right => B
  | .peek => G
  | .add k h => I (render k) [S,OutputGuard.T,D3 (render h)]
def parse : Tree → Instr
  | app (app S (app S (app (app S (app S (app (app S (app S k)) (app S (app S (app S h)))))) (app S S)))) S =>
      .add (parse k) (parse h)
  | app _ (app S (app S (app S S))) => .right
  | app _ (app S (app (app S S) S)) => .peek
  | _ => .left

theorem large (u : Instr) : Big (render u) := by
  induction u with
  | left => exact Engine.base
  | right => exact ⟨Well.bb,Bank.Bok⟩
  | peek => exact ⟨Well.gg,by intro e; cases e⟩
  | add k h a b =>
    exact ⟨Well.inst a.1 (l:=[S,OutputGuard.T,D3 (render h)]) (by simp [Well.triple b.1]),
      by intro e; cases e⟩

/-- Count each installed instruction separately. Right exits are forbidden
    here, even with no left word. No value is returned on fuel exhaustion. -/
def run : Nat → Instr → List Instr → List Instr → Option (List Tree)
  | 0,_,_,_ => none
  | _+1,.left,[],r => some (r.map render)
  | n+1,.left,h::l,r => run n h l r
  | _+1,.right,_,[] => none
  | n+1,.right,l,h::r => run n h l r
  | _+1,.peek,_,[] => none
  | n+1,.peek,l,h::r => run n h l (h::r)
  | n+1,.add k h,l,r => run n k (h::l) (h::r)
theorem sound {n k l r o} (h : run n k l r = some o) :
    Eval (render k) (l.map render) (r.map render) false o := by
  induction n generalizing k l r with
  | zero => contradiction
  | succ n ih =>
    cases k with
    | left =>
      cases l with
      | nil =>
        change some (r.map render) = some o at h
        cases h
        exact .miss _
      | cons j l => exact .left (ih (k:=j) (l:=l) (r:=r) h)
    | right =>
      cases r with
      | nil => contradiction
      | cons j r => exact .right (ih (k:=j) (l:=l) (r:=r) h)
    | peek =>
      cases r with
      | nil => contradiction
      | cons j r => exact .peek (ih (k:=j) (l:=l) (r:=j::r) h)
    | add f j =>
      exact .put (large j) (large f) (ih (k:=f) (l:=j::l) (r:=j::r) h)

def row (j : Nat) := (rows[j]?).getD ⟨0,.probe,0,[],0,none,3⟩
def Claim (v : Version) (j : Nat) :=
  Eval (Ledger.selected v (row j)) [] [] false (addition v (row j))
def Ticket (v : Version) (j n : Nat) :=
  let p := Ledger.selected v (row j)
  render (parse p) = p ∧ run n (parse p) [] [] = some (addition v (row j))
theorem redeem (v : Version) (j n : Nat) (h : Ticket v j n) : Claim v j := by
  have g := sound h.2
  rw [h.1] at g
  exact g

theorem probes (v : Version) : Claim v 0 ∧ Claim v 41 ∧ Claim v 44 ∧ Claim v 46 :=
  ⟨.miss [],.miss [],.miss [],.miss []⟩
theorem complete (v : Version) (h : ∀ j, j < 47 → Claim v j) : Writes v := by
  intro i e
  obtain ⟨j,k,f⟩ := List.getElem_of_mem e
  have b : row j = i := by
    simp only [row,List.getElem?_eq_getElem k,f,Option.getD_some]
  rw [← b]
  exact h j k

#print axioms Relay.Invoice.large
#print axioms Relay.Invoice.sound
#print axioms Relay.Invoice.redeem
#print axioms Relay.Invoice.probes
#print axioms Relay.Invoice.complete
end Relay.Invoice
