import RelayCacheTransmit

/- A message is the bounded packet plus the query vector of the two
   arms. The packet before any prior cut is read in the outside order. -/
namespace Relay.Cache
open Bare Bare.Tree Contract
open Question (DFA Cube)
open Tagged (Term Allowed Silent anchor tail)
open Tagged.Term
open Early (Opened Clear Seek)
open Markers (note)
open Inverse (gate)
open Look (scan arms)
open Horizon (eval)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {n m : Nat} {x y a : Tree} {d : Term} {l : List Tree}
  {Q : DFA n m} {V : Tree → Cube n m} {b : Message n m}

def report (Q : DFA n m) (V : Tree → Cube n m) (x : Tree) : Option (Message n m) :=
  (DirectRead.atCut Q V (scan x).2).map (fun c => (Question.code n x,c))

theorem flagged (h : report Q V x=some b) : Opened x := by
  unfold report DirectRead.atCut at h
  cases e : arms (scan x).2 with
  | none => rw [e] at h;contradiction
  | some t => obtain ⟨a,b⟩ := t;exact ⟨_,_,e⟩

theorem provided (Q : DFA n m) (V : Tree → Cube n m) (h : Opened x) :
    ∃ b,report Q V x=some b := by
  obtain ⟨a,b,g⟩ := h
  rw [report,DirectRead.atCut,g]
  exact ⟨_,rfl⟩

theorem extendReport (h : report Q V x=some b) (e : note a≠some 8) :
    report Q V (app x a)=some (add (note a).toList b) := by
  unfold report Question.code at h ⊢
  obtain ⟨c,d,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [Tagged.noTag e,d,Option.map_some]
  have z (B : Nat) (u v : List Nat) :
      (u++v.take B).take B=(u++v).take B := by
    rw [List.take_append,List.take_append,List.take_take,Nat.min_eq_left (Nat.sub_le B u.length)]
  simp only [add,z]

theorem sent (h : report Q V x=some b) (e : Silent l) :
    report Q V (chain x l)=some (deliver l b) := by
  induction l generalizing x b with
  | nil => exact h
  | cons a l ih =>
    exact ih (extendReport h (a:=a) (e _ (by simp))) (fun _ z => e _ (List.mem_cons_of_mem _ z))

def Valid (Q : DFA n m) (V : Tree → Cube n m) (x : Tree) (b : Message n m) :=
  ∃ y, Seek x y ∧ report Q V y=some b

theorem Valid.pass (h : Valid Q V x b) (a : Allowed x l) :
    Valid Q V (chain x l) (deliver l b) := by
  obtain ⟨y,s,k⟩ := h
  exact ⟨_,(Tagged.extendSeek s (flagged k) a).1,sent k a.1⟩

#print axioms Relay.Cache.flagged
#print axioms Relay.Cache.provided
#print axioms Relay.Cache.extendReport
#print axioms Relay.Cache.sent
#print axioms Relay.Cache.Valid.pass
end Relay.Cache
