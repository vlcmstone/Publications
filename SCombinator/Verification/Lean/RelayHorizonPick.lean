import RelayHorizonStep

/- The first successful cached answer is used. If a probe returns no
   answer, an actual cut or signal stops the attempt immediately. -/
namespace Relay.Horizon
open Bare Bare.Tree
open Tagged (Term step History erase)
open Tagged.Term
open Early (Clear)
open Inverse (out)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {α β : Type}

def pick (probe : α → Option β) (go : α → Bool) : (j : Nat) → Layer α j → Option β
 | 0,_ => none
 | j+1,u => (out u.2).bind (fun a =>
    match probe (read α j a) with
    | some b => some b
    | none => if go (read α j a) then pick probe go j a else none)

theorem invariant (probe : α → Option β) (go : α → Bool) (x : α) (j : Nat)
    (u : Layer α j) : pick probe go j (replace x j u)=pick probe go j u := by
  cases j <;> rfl

variable {f : α → α → α} {A : Tree → α} {probe : α → Option β} {go : α → Bool}
  {x : Tree} {d t : Term} {b : β} {j i k : Nat}

theorem advance (e : step d=some t) (f : α → α → α) (A : Tree → α)
    (probe : α → Option β) (go : α → Bool) (j : Nat) :
    pick probe go (j+1) (profile f A (j+1) d) =
      match probe (eval f A t) with
      | some a => some a
      | none => if go (eval f A t) then pick probe go j (profile f A j t) else none := by
  rw [pick,next,e,Option.map_some,Option.bind_some,top]

theorem selected (ok : ∀ t,go (eval f A t)=true ↔ Clear (Tagged.erase t))
    (h : History x i d) (c : Clear (Tagged.erase d)) (e : pick probe go j (profile f A j d)=some b) :
    ∃ k t,i<k ∧ k≤i+j ∧ History x k t ∧ probe (eval f A t)=some b := by
  induction j generalizing i d with
  | zero => contradiction
  | succ j ih =>
    cases a : step d with
    | none => rw [pick,next,a] at e;contradiction
    | some t =>
      rw [advance a] at e
      cases r : probe (eval f A t) with
      | some y =>
        rw [r] at e
        cases e
        exact ⟨i+1,_,by omega,by omega,h.next c a,r⟩
      | none =>
        rw [r] at e
        by_cases g : go (eval f A t)=true
        · simp only [g,ite_true] at e
          obtain ⟨k,s,u,v,m,n⟩ := ih (h.next c a) ((ok t).mp g) e
          exact ⟨k,s,by omega,by omega,m,n⟩
        · simp [g] at e

theorem missed (ok : ∀ t,go (eval f A t)=true ↔ Clear (Tagged.erase t))
    (e : pick probe go j (profile f A j (old x))=none)
    (h : History x i d) (p : 0<i) (b : i≤j) :
    probe (eval f A d)=none ∧
      (Clear (Tagged.erase d) → pick probe go (j-i) (profile f A (j-i) d)=none) := by
  induction h with
  | init => omega
  | @next k d t h c a ih =>
    have u : pick probe go (j-k) (profile f A (j-k) d)=none := by
      by_cases z : k=0
      · subst k;cases h;exact e
      · exact (ih (by omega) (by omega)).2 c
    rw [show j-k=j-(k+1)+1 by omega,advance a] at u
    cases r : probe (eval f A t) with
    | some y => rw [r] at u;contradiction
    | none =>
      refine ⟨rfl,fun g => ?_⟩
      rw [r] at u
      simpa only [(ok t).mpr g,ite_true] using u

#print axioms Relay.Horizon.invariant
#print axioms Relay.Horizon.advance
#print axioms Relay.Horizon.selected
#print axioms Relay.Horizon.missed
end Relay.Horizon
