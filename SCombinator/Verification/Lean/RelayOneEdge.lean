import RelaySamples

/- A genuine one-step witness in both directions. A missing transition
   adds exactly one terminal result at the unchanged configuration. -/
namespace Relay.Report
open Bare Bare.Tree Free
open Blocks (Version)
open Search (Bits)
open Look (Label)
open Forest (seed observe Mask Request Includes)
open LeftmostH (Step)
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u w : Bits} {x y z a b : Tree} {i : Bool}
  {s r : Bits} {e : Label n} {P Q : Mask}
open Ladder (Add Series)
open Canopy (Shape Extends)
open Forest (has)
variable {l q : Shape}



theorem first (h : Path (seed v p M w) x) (g : Path x z)
    (f : SameOff n s x z) (off : observe n x s=none) (on : observe n z s=some e)
    (r₀ : Bits) (a : Label n) (old : observe n x r₀=some a) :
    ∃ y t, Path x y ∧ Step y t ∧ SameOff n s y t ∧ observe n y r₀=some a ∧
      observe n y s=none ∧ observe n t s=some e := by
  induction g with
  | nil => rw [off] at on;contradiction
  | @more x y z u g ih =>
    have step := Path.more u (.nil _)
    obtain ⟨i,j⟩ := between h f step g
    cases b : observe n y s with
    | none =>
      obtain ⟨_,_,p,r⟩ := ih (h.trans step) j b on ((sound h old).2 y step)
      exact ⟨_,_,step.trans p,r⟩
    | some t =>
      have k := (sound (h.trans step) b).2 _ g
      exact ⟨_,_,.nil _,u,i,old,off,b.trans (k.symm.trans on)⟩

theorem single (s : Bits) : ∃ a b, Add s a b := by
  induction s with
  | nil => exact ⟨_,_,.root⟩
  | cons i s ih =>
    obtain ⟨_,_,k⟩ := ih
    cases i
    · exact ⟨_,_,.left .leaf k⟩
    · exact ⟨_,_,.right .leaf k⟩

theorem borders (s : Bits) (i : Bool) :
    ∃ l r b, Add (s++[i]) (.fork l r) b ∧ has (.fork l r) s=true := by
  induction s with
  | nil =>
    cases i
    · exact ⟨_,_,_,.left .leaf .root,rfl⟩
    · exact ⟨_,_,_,.right .leaf .root,rfl⟩
  | cons j s ih =>
    obtain ⟨l,r,b,k,h⟩ := ih
    cases j
    · exact ⟨_,_,_,.left .leaf k,h⟩
    · exact ⟨_,_,_,.right .leaf k,h⟩

def Added (v : Version) (p : Fin n) (M : ROM.Machine n) (w s : Bits) (i : Bool)
    (c : Tape.Cfg n) (e : Label n) :=
  ∃ x y, Path (seed v p M w) x ∧ Step x y ∧ SameOff n (s++[i]) x y ∧
    observe n x s=some (c,none) ∧ observe n x (s++[i])=none ∧ observe n y (s++[i])=some e

theorem oneEdge (v : Version) (p : Fin n) (M : ROM.Machine n) (w s : Bits)
    (i : Bool) (c : Tape.Cfg n) (e : Label n) :
    Added v p M w s i c e ↔
      Forest.source M s (Contract.input p w)=some (c,none) ∧
      Forest.source M (s++[i]) (Contract.input p w)=some e := by
  constructor
  · rintro ⟨_,_,h,k,_,g,_,q⟩
    exact ⟨(sound h g).1,(sound (h.trans (.more k (.nil _))) q).1⟩
  · rintro ⟨a,b⟩
    obtain ⟨l,r,q,t,h⟩ := borders s i
    obtain ⟨_,k⟩ := room v p M w l r
    obtain ⟨_,m,g,f⟩ := isolated k t
    obtain ⟨_,_,j,z⟩ := first k.path g f (by rw [k.exactAt,t.new.1];rfl)
      (by rw [m.exactAt,t.new.2];exact b) s (c,none) (by rw [k.exactAt,h];exact a)
    exact ⟨_,_,k.path.trans j,z⟩

def action (M : ROM.Machine n) (i : Bool) (c : Tape.Cfg n) : Label n :=
  match M i c.q c.a with
  | none => (c,some (Cycle.result c))
  | some (z,w,d) => (Tape.move c z w d,none)

theorem child {c₀ : Tape.Cfg n} (g : Forest.source M s c₀=some (c,none)) (i : Bool) :
    Forest.source M (s++[i]) c₀=some (action M i c) := by
  induction s generalizing c₀ with
  | nil =>
    cases g
    rw [List.nil_append,Forest.source.eq_def,action]
    dsimp only
    cases h : M i c.q c.a with
    | none => rfl
    | some z => obtain ⟨_,_,_⟩ := z;rfl
  | cons j s ih =>
    rw [List.cons_append,Forest.source.eq_def]
    rw [Forest.source.eq_def] at g
    dsimp only at g ⊢
    cases k : M j c₀.q c₀.a with
    | none => rw [k] at g;cases s <;> cases g
    | some a =>
      obtain ⟨_,_,_⟩ := a
      rw [k] at g
      exact ih g

theorem correspondence (v : Version) (p : Fin n) (M : ROM.Machine n) (w s : Bits)
    (i : Bool) (c : Tape.Cfg n) (e : Label n) :
    Added v p M w s i c e ↔ Forest.source M s (Contract.input p w)=some (c,none) ∧ e=action M i c := by
  rw [oneEdge]
  constructor
  · rintro ⟨h,k⟩;exact ⟨h,Option.some.inj (k.symm.trans (child h i))⟩
  · rintro ⟨h,rfl⟩;exact ⟨h,child h i⟩

#print axioms Relay.Report.first
#print axioms Relay.Report.borders
#print axioms Relay.Report.oneEdge
#print axioms Relay.Report.child
#print axioms Relay.Report.correspondence
end Relay.Report
