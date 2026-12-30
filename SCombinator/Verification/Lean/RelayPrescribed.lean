import RelayAnywhere

/- The slice carrying the first new answer can be located in the
   actual free path. Its prefix and suffix are silent for W. -/
namespace Relay.Focus
open Bare Bare.Tree Free
open Blocks (Version)
open Search (Bits)
open Look (Label)
open Forest (seed observe Mask Request Includes)
open LeftmostH (Step)
open Report (action)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u w : Bits} {x y z a b : Tree} {i : Bool}
  {s r : Bits} {e : Label n} {P Q : Mask}

theorem pivot (h : Path (seed v p M w) x) (g : Path x z)
    (f : Joint n s x z) (off : W n x s=none) (on : W n z s=some e) :
    ∃ a b, Path x a ∧ Step a b ∧ Path b z ∧ Joint n s a b ∧
      W n a=W n x ∧ W n b=W n z := by
  induction g with
  | nil => rw [off] at on;contradiction
  | @more x y z u g ih =>
    have step := Path.more u (.nil _)
    obtain ⟨i,j⟩ := both h f step g
    rcases singleChange h f.2 step g off with k|k
    · obtain ⟨a,b,t,d,l,m,q,r⟩ := ih (h.trans step) j (by rw [k];exact off) on
      exact ⟨a,b,step.trans t,d,l,m,q.trans k,r⟩
    · exact ⟨x,y,.nil _,u,g,i,rfl,k⟩

theorem prescribed (h : Path (seed v p M w) x) (q : W n x s=some (c,none))
    (k : W n x (s++[i])=none) :
    ∃ a b z, Path x a ∧ Step a b ∧ Path b z ∧
      W n a=W n x ∧ W n b=W n z ∧ Joint n (s++[i]) a b ∧
      W n b (s++[i])=some (action M i c) ∧ observe n z=W n z ∧
      (∀ t, Path x t → Path t a → W n t=W n x) ∧
      (∀ t, Path b t → Path t z → W n t=W n z) := by
  obtain ⟨y,z,d,f,_,w',e,o,_,j⟩ := anywhere h q k
  obtain ⟨a,b,t,i,l,m,u,v⟩ := pivot (h.trans d) f j (by rw [w'];exact k) o
  have g := d.trans t
  have r := u.trans w'
  refine ⟨a,b,z,g,i,l,r,v,m,by rw [v];exact o,e,?_,?_⟩
  · intro y p q
    exact funext fun s => (middle h p q (congrFun r.symm s)).symm
  · intro y p q
    have d := h.trans (g.trans (.more i (.nil _)))
    exact funext fun s => (middle d p q (congrFun v s)).symm.trans (congrFun v s)

#print axioms Relay.Focus.pivot
#print axioms Relay.Focus.prescribed
end Relay.Focus
