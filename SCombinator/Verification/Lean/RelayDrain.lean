import RelayBottom
import RelayMass

/- Only left B instructions may be replaced everywhere in a derivation.
   The right stack is inspected by G and must be kept literally. -/
namespace Relay.Drain
open Bare Bare.Tree Input Homogeneous
open Machine (Eval Large)
open Drive (Big)
open Packets (b)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {k : Tree} {l r o : List Tree} {v : Bool}

def mirror : Forest → Forest
  | .nil => .nil
  | .cons c t => cat (mirror t) (cat (mirror c) c)
theorem reflected (p : Forest) : main (mirror p) = echo p := by
  induction p with
  | nil => rfl
  | cons c t hc ht =>
    rw [mirror,(add _ _).2.1,(add _ _).2.1,hc,ht,echo]
    have := balance c
    omega
def words (p : Forest) := render B p
theorem catWords (p q : Forest) : words (cat p q) = words p ++ words q :=
  renderCat B p q
theorem large (p : Forest) : Large (words p) := by
  induction p with
  | nil => intro t h; cases h
  | cons c t hc ht =>
    intro x h
    change x ∈ op B (words c) :: words t at h
    rcases List.mem_cons.mp h with rfl|e
    · exact ⟨Well.make Well.bb (fun a e => (hc a e).1),Bank.opB _⟩
    · exact ht _ e

/-- Completely drain the right forest before using the underlying right
    word. Witnesses may ask for either outcome and any residual word. -/
theorem clear (p : Forest) (h : Eval B (words (mirror p) ++ l) r v o) :
    Eval B l (words p ++ r) v o := by
  induction p generalizing l r with
  | nil => exact h
  | cons c t hc ht =>
    rw [mirror,catWords,catWords,List.append_assoc,List.append_assoc] at h
    have d := ht h
    have e := hc d
    exact .right (Machine.install (k:=B) ⟨Well.bb,Bank.Bok⟩ (large c) e)

inductive Align : List Tree → List Tree → Prop where
  | id (l : List Tree) : Align l l
  | push (a : Tree) {l r : List Tree} : Align l r → Align (a::l) (a::r)
  | grow (c p : Forest) (l : List Tree) :
      Align (B :: (b (cost c + main p) ++ l)) (op B (words c) :: (words p ++ l))
theorem same (p : Forest) (l : List Tree) :
    Align (b (main p) ++ l) (words p ++ l) := by
  cases p with
  | nil => exact .id _
  | cons c p =>
    rw [main,Nat.add_assoc,Nat.one_add,b,List.replicate_succ]
    exact .grow c p l
theorem lift (u : Eval k l r v o) {m} (q : Align l m) : Eval k m r v o := by
  induction u generalizing m with
  | put h g _ ih => exact .put h g (ih (.push _ q))
  | right _ ih => exact .right (ih q)
  | peek _ ih => exact .peek (ih q)
  | miss => cases q; exact .miss _
  | hit => cases q; exact .hit
  | left _ ih =>
    cases q with
    | id => exact .left (ih (.id _))
    | push _ e => exact .left (ih e)
    | grow c p l =>
      have d := same (cat (mirror c) (cat c p)) l
      have e : main (cat (mirror c) (cat c p)) = cost c + main p := by
        rw [(add _ _).2.1,(add _ _).2.1,reflected]
        have := balance c
        omega
      rw [e,catWords,catWords,List.append_assoc,List.append_assoc] at d
      have g := clear c (ih d)
      exact .left (Machine.install (k:=B) ⟨Well.bb,Bank.Bok⟩ (large c) g)

theorem duplicate (p : Forest) (h : Eval B (b (cost p) ++ l) r v o) :
    Eval B (words p ++ l) (words p ++ r) v o := by
  have d := same (cat (mirror p) p) l
  have e : main (cat (mirror p) p) = cost p := by
    rw [(add _ _).2.1,reflected]
    have := balance p
    omega
  rw [e,catWords,List.append_assoc] at d
  exact clear p (lift h d)
theorem mass (n : Nat) (h : Eval B (b n ++ l) r v o) :
    Eval B (Input.mass B n ++ l) (Input.mass B n ++ r) v o := by
  rw [← compiled B n]
  apply duplicate (compress n)
  rw [weight]
  exact h

#print axioms Relay.Drain.reflected
#print axioms Relay.Drain.clear
#print axioms Relay.Drain.lift
#print axioms Relay.Drain.duplicate
#print axioms Relay.Drain.mass
end Relay.Drain
