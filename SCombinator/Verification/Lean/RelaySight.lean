import RelayPacketRead

/- Read a finite address with the already extracted initial header.
   No transition table is supplied to the observer. -/
namespace Relay.Look
open Bare Bare.Tree Service Canopy
open Contract (chain)
open Markers (note Detached)
open Blocks (Version)
open Search (Bits)
open LeftmostH (ar)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u : Bits} {ids : List Nat} {x y a b : Tree} {r : List Tree}

abbrev Label (n : Nat) := Tape.Cfg n × Option Bits
abbrev Entry (n : Nat) := Bits ⊕ Tape.Cfg n

def spot (p : Fin n) (c : Tape.Cfg n) (x : Tree) : Option (Entry n) :=
  if (scan x).1=[] then
    if (scan x).2=none ∧ Beacon.flag ∈ (Bare.args x []).drop 2
    then some (.inl (Interfaces.stream x)) else none
  else
    (decode p (scan x).1).map (fun (z,w,d) => .inr (Tape.move c z w d))

def target (M : ROM.Machine n) (c : Tape.Cfg n) (i : Bool) : Entry n :=
  match M i c.q c.a with
  | none => .inl (Cycle.result c)
  | some (z,w,d) => .inr (Tape.move c z w d)

theorem stopped {w} (g : Done v w x) : spot p c x=some (.inl w) := by
  obtain ⟨_,f,k,h⟩ := halt g
  unfold Beacon.On at k
  simp [spot,f,k,h]

theorem running {q : Shape} {z : Fin n} {w d : Bool}
    (g : Placed v p M u q (Tape.move c z w d) (Canopy.packet p z w d) x) :
    spot p c x=some (.inr (Tape.move c z w d)) := by
  have b : Canopy.packet p z w d ≠ [] := by intro e;cases e
  have k := (aligned g (packet _ _ _ _)).2
  simp [spot,k,b,recover]

theorem edge {i : Bool} {q : Shape} (g : Edge v p M (Placed v p M u q) c i x) :
    spot p c x=some (target M c i) := by
  unfold Edge at g
  unfold target
  cases e : M i c.q c.a with
  | none => rw [e] at g; exact stopped g
  | some a => obtain ⟨z,w,d⟩ := a;rw [e] at g;exact running g

def terminal (c : Tape.Cfg n) (w rest : Bits) : Option (Label n) :=
  if rest=[] then some (c,some w) else none

def walk (p : Fin n) : Bits → Tape.Cfg n → Tree → Option (Label n)
  | [],c,_ => some (c,none)
  | i::s,c,x =>
    match arms (scan x).2 with
    | none => none
    | some (a,b) =>
      let y := bif i then b else a
      match spot p c y with
      | none => none
      | some (.inl w) => terminal c w s
      | some (.inr d) => walk p s d y

def answer (M : ROM.Machine n) : Bits → Shape → Tape.Cfg n → Option (Label n)
  | [],_,c => some (c,none)
  | _::_,.leaf,_ => none
  | i::s,.fork l r,c =>
    match M i c.q c.a with
    | none => terminal c (Cycle.result c) s
    | some (z,w,d) => answer M s (bif i then r else l) (Tape.move c z w d)

theorem select {l r : Shape} {t : List Tree} (h : Hinge t ids) (k : 8∉ids)
    (f : Edge v p M (Placed v p M u l) c false a)
    (_d : Edge v p M (Placed v p M u r) c true b) :
    arms (scan (duo a b t)).2=some (a,b) := by
  simp [fork h k,arms,heads f]

theorem correct {q : Shape} (g : Placed v p M u q c ids x) (h : 8∉ids) (s : Bits) :
    walk p s c x=answer M s q c := by
  induction s generalizing q c ids x with
  | nil => rfl
  | cons i s ih =>
    cases q with
    | leaf =>
      have k := (openNode g h).2
      rw [walk,k]
      rfl
    | fork l r =>
      rw [Placed] at g
      obtain ⟨a,b,t,rfl,k,_,f,d⟩ := g
      have j : Edge v p M (Placed v p M u (bif i then r else l)) c i (bif i then b else a) := by
        cases i
        · exact f
        · exact d
      have e := edge j
      rw [walk,select k h f d,answer]
      simp only [e]
      unfold Edge at j
      unfold target
      cases z : M i c.q c.a with
      | none => rfl
      | some a =>
        obtain ⟨q,w,d⟩ := a
        rw [z] at j
        exact ih (q:=bif i then r else l) (c:=Tape.move c q w d) j (packet _ _ _ _)

#print axioms Relay.Look.stopped
#print axioms Relay.Look.running
#print axioms Relay.Look.edge
#print axioms Relay.Look.select
#print axioms Relay.Look.correct
end Relay.Look
