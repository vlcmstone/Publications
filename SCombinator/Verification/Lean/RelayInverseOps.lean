import RelayInverseStep

/- Closure under pairing and finite control, and the preimage under H of
   any recognized observable. The option distinguishes an absent step. -/
namespace Relay.Inverse
open Bare Bare.Tree
open Column (Observer Recognized fold product both)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {α β γ δ : Type} {p : Tree → β} {q : Tree → γ}

def Regular (p : Tree → β) :=
  ∃ (α : Type) (d : Observer α) (f : α → β), ∀ x, f (d.run x)=p x

theorem Regular.change {p' : Tree → β} (h : Regular p) (e : ∀ t, p t=p' t) : Regular p' := by
  rw [← funext e];exact h

theorem Regular.map (h : Regular p) (f : β → γ) :
    Regular (fun t => f (p t)) := by
  obtain ⟨_,d,g,v⟩ := h
  exact ⟨_,d,fun a => f (g a),fun t => congrArg f (v t)⟩

def zip (d : Observer α) (e : Observer γ) (x y : α × γ) :=
  (d.pair x.1 y.1,e.pair x.2 y.2)

theorem zipOK (d : Observer α) (e : Observer γ) (t : Tree) :
    fold (d.start,e.start) (zip d e) t=(d.run t,e.run t) := by
  induction t with
  | S => rfl
  | app a b l r => rw [fold,l,r];rfl

def parallel (d : Observer α) (e : Observer γ) : Observer (α × γ) :=
  ⟨(d.start,e.start),zip d e,product Prod.mk d.states e.states,by
     intro t
     rw [zipOK]
     exact both Prod.mk (d.runOK t) (e.runOK t)⟩

theorem Regular.apply (h : Regular p) (j : Regular q) (f : β → γ → δ) :
    Regular (fun x => f (p x) (q x)) := by
  obtain ⟨_,d,g,u⟩ := h
  obtain ⟨_,e,k,v⟩ := j
  refine ⟨_,parallel d e,fun a => f (g a.1) (k a.2),?_⟩
  intro t
  have z : (parallel d e).run t=(d.run t,e.run t) := zipOK d e t
  simp only [z,u,v]

theorem Regular.inverse (h : Regular p) : Regular (fun x => (H x).map p) := by
  obtain ⟨_,d,g,u⟩ := h
  refine ⟨_,lift d,fun a => (out a.2).map g,?_⟩
  intro t
  dsimp only
  rw [(lifted d t).2]
  cases H t with
  | none => rfl
  | some a => exact congrArg some (u a)

theorem Regular.bind {p : Tree → Option β} (h : Regular p) :
    Regular (fun x => (H x).bind p) := by
  apply (h.inverse.map (fun x => x.join)).change
  intro t
  cases H t <;> rfl

theorem Regular.orbit (h : Regular p) (k : Nat) :
    Regular (fun x => (Bare.orbit x k).map p) := by
  induction k with
  | zero => exact h.map some
  | succ k ih =>
    apply ih.bind.change
    intro x
    cases e : H x with
    | none =>
      have f : ∀ i, Bare.orbit x (i+1)=none := by
        intro i
        induction i with
        | zero => exact e
        | succ i g => rw [Bare.orbit,g];rfl
      rw [f];rfl
    | some a => rw [Free.shift e];rfl

theorem preimage {p : Tree → Bool} (h : Recognized p) (k : Nat) :
    Recognized (fun t => (Bare.orbit t k).getD t |> p) := by
  have r : Regular p := h
  apply Regular.change ((r.orbit k).apply r (fun x b => x.getD b))
  intro t
  cases Bare.orbit t k <;> rfl

#print axioms Relay.Inverse.Regular.apply
#print axioms Relay.Inverse.Regular.inverse
#print axioms Relay.Inverse.Regular.bind
#print axioms Relay.Inverse.Regular.orbit
#print axioms Relay.Inverse.preimage
end Relay.Inverse
