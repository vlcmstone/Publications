import RelayRadiusReader
import RelayTrailer

/- A query state reads a finite address. The accepting test may depend
   jointly on its final state, the tape control and the terminal bit. -/
namespace Relay.Question
open Bare Bare.Tree
open Search (Bits)
open Look (Label scan arms spot terminal decode)
open Radius (inspect reader)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {n m : Nat} {p q z : Fin n} {d : Fin m} {c : Tape.Cfg n}
  {a b x y : Tree} {s : Bits} {ids : List Nat} {w i : Bool}

structure DFA (n m : Nat) where
  start : Fin m
  next : Fin m → Bool → Fin m
  test : Fin n → Fin m → Bool → Bool

variable {Q : DFA n m}

def advance (Q : DFA n m) : Fin m → Bits → Fin m
 | d,[] => d
 | d,i::s => advance Q (Q.next d i) s

def found (Q : DFA n m) (d : Fin m) (f : Bits → Option (Label n)) : Prop :=
  ∃ s a, f s=some a ∧ Q.test a.1.q (advance Q d s) a.2.isSome=true

def step (p : Fin n) (c : Tape.Cfg n) (x : Tree) (s : Bits) : Option (Label n) :=
  match spot p c (inspect x) with
  | none => none
  | some (.inl w) => terminal c w s
  | some (.inr u) => reader p s u (inspect x)

def side (Q : DFA n m) (p : Fin n) (c : Tape.Cfg n) (d : Fin m) (x : Tree) :=
  found Q d (step p c x)

def below (Q : DFA n m) (p : Fin n) (c : Tape.Cfg n) (d : Fin m) (x : Tree) :=
  ∃ a b, arms (scan x).2=some (a,b) ∧
    (side Q p c (Q.next d false) a ∨ side Q p c (Q.next d true) b)

theorem split :
    found Q d (fun s => reader p s c x) ↔ Q.test c.q d false=true ∨ below Q p c d x := by
  constructor
  · rintro ⟨s,a,h,k⟩
    cases s with
    | nil => cases h;exact .inl k
    | cons i s =>
      change reader p (i::s) c x=some a at h
      rw [reader] at h
      cases g : arms (scan x).2 with
      | none => rw [g] at h; contradiction
      | some z =>
        obtain ⟨b,t⟩ := z
        rw [g] at h
        refine .inr ⟨b,t,g,?_⟩
        cases i with
        | false => exact .inl ⟨s,a,h,k⟩
        | true => exact .inr ⟨s,a,h,k⟩
  · rintro (k|⟨a,b,e,h⟩)
    · exact ⟨[],_,rfl,k⟩
    rcases h with ⟨s,t,f,q⟩|⟨s,t,f,q⟩
    · exact ⟨false::s,t,by change reader p (false::s) c x=some t;rw [reader,e];exact f,q⟩
    · exact ⟨true::s,t,by change reader p (true::s) c x=some t;rw [reader,e];exact f,q⟩

theorem absent (e : spot p c (inspect x)=none) : ¬side Q p c d x := by
  rintro ⟨s,a,h,_⟩
  rw [step,e] at h
  contradiction

theorem stopped {o : Bits} (e : spot p c (inspect x)=some (.inl o)) :
    side Q p c d x ↔ Q.test c.q d true=true := by
  constructor
  · rintro ⟨s,a,h,k⟩
    rw [step,e] at h
    change terminal c o s=some a at h
    unfold terminal at h
    split at h
    · subst s;cases h;exact k
    · contradiction
  · exact fun k => ⟨[],(c,some o),by rw [step,e];rfl,k⟩

theorem running {u : Tape.Cfg n} (e : spot p c (inspect x)=some (.inr u)) :
    side Q p c d x ↔ Q.test u.q d false=true ∨ below Q p u d (inspect x) := by
  have t : step p c x=(fun s => reader p s u (inspect x)) := by
    funext s
    rw [step,e]
  unfold side
  rw [t]
  exact split

theorem fits (p q : Fin n) (w d : Bool) :
    (Canopy.packet p q w d).length < Trailer.width n+3 := by
  have t := Trailer.fits (ROM.rename p q)
  simp only [Canopy.packet,Events.code,List.length_cons,List.length_append,
    List.length_map,List.length_reverse,List.length_nil]
  omega

theorem truncated (p : Fin n) (ids : List Nat) :
    decode p (ids.take (Trailer.width n+3)) = decode p ids := by
  by_cases k : ids.length≤Trailer.width n+3
  · rw [List.take_of_length_le k]
  have no (s : List Nat) (d : Trailer.width n+3 ≤ s.length) : decode p s=none := by
    cases e : decode p s with
    | none => rfl
    | some t =>
      obtain ⟨z,w,i⟩ := t
      have u := Look.only e
      rw [u] at d
      exact (Nat.not_lt.mpr d (fits p z w i)).elim
  rw [no, no ids (by omega)]
  rw [List.length_take];omega

#print axioms Relay.Question.split
#print axioms Relay.Question.absent
#print axioms Relay.Question.stopped
#print axioms Relay.Question.running
#print axioms Relay.Question.fits
#print axioms Relay.Question.truncated
end Relay.Question
