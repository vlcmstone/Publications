import RelayMessage
import RelayGraph

/- Connect one physical arm to the precise log of one tape instruction.
   Finite blanks in r are kept in the scan, including trailing zeros. -/
namespace Relay.Canopy
open Rows Service Bare Bare.Tree Compile
open Growth (LargePath)
open Blocks (Version)
open _root_.Relay.Cycle (scan config image)
open ROM (little rename)
open Search (Bits)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u : Bits} {ids : List Nat} {x y : Tree}

def packet (p z : Fin n) (w d : Bool) :=
  Events.code w d (little (rename p z).val).reverse
def before (a : Decision.St) : Rows.State := ⟨.fork,[],a.r,a.l,Tape.top a.r::a.q,a.x,[]⟩
def Node (v : Version) (p : Fin n) (M : ROM.Machine n) (u : Bits) (c : Tape.Cfg n)
    (ids : List Nat) (x : Tree) :=
  ∃ a, Cycle.Represents p (image p M u) c a ∧ At v rows (embed a) ids x
def Done (v : Version) (w : Bits) (x : Tree) :=
  (∃ z l, x=Start.cursor v [] z l ∧ Detach.Both l [] w) ∧
  ∀ y, Free.Path x y → Beacon.On y ∧ Interfaces.stream y=w

def Outcome (v : Version) (p : Fin n) (M : ROM.Machine n) (u : Bits) (c : Tape.Cfg n)
    (i : Bool) (x : Tree) :=
  match M i c.q c.a with
  | none => Done v (Cycle.result c) x
  | some (z,w,d) => Node v p M u (Tape.move c z w d) (packet p z w d) x

theorem travel {s t : Rows.State} (law : Laws v) (g : At v rows s [] x)
    (e : Events.Trace s ids t) :
    ∃ y, Free.Path x y ∧ At v rows t ids y := by
  obtain ⟨_,f,rfl⟩ := e
  obtain ⟨_,_,_,h,k⟩ := Service.logPath law f g
  exact ⟨_,Debris.reach h,k⟩

theorem closeEmpty {s : Rows.State} (law : Laws v) (g : At v rows s [] x) (q : s.pc = .stop) :
    ∃ y, Free.Path x y ∧ Done v s.out y := by
  have a : rows = ([] ++ rows) ++ [] := by simp
  have h : At v (rows++[]) s [] x := by simpa using g
  obtain ⟨_,_,f,z,l,_,r,_,rfl⟩ := bypass law a (Rows.stopDisabled q) h
  exact ⟨_,Debris.reach f,⟨_,_,rfl,r⟩,(finish (s:=s) (z:=z) (v:=v) r).2⟩

theorem opened (s : Fin n) (p : Fin n) (r l data : Bits) (i : Bool) :
    child (before (scan p s r l data)) i =
      lookup r l (Search.state .dec [] (i::Tape.top r::little (rename p s).val) data) := by
  cases i <;> rfl

theorem descend (law : Laws v) (s : Fin n) (r l : Bits) (i : Bool)
    (g : At v rows (child (before (scan p s r l (image p M u))) i) [] x) :
    ∃ y, Free.Path x y ∧ Outcome v p M u (config s r l) i y := by
  rw [opened] at g
  obtain ⟨y,z,h,q⟩ := ROM.locate p s M (Tape.top r) i u
  unfold Outcome
  change ∃ t, Free.Path x t ∧ (match M i s (Tape.top r) with
    | none => Done v (Cycle.result (config s r l)) t
    | some (a,b,d) => Node v p M u (Tape.move (config s r l) a b d) (packet p a b d) t)
  cases e : M i s (Tape.top r) with
  | none =>
    rw [e,ROM.record] at q
    obtain ⟨t,z'⟩ := Events.absent r y l z
    have path := Events.Trace.join (Events.locate r l q) z'
    obtain ⟨_,f,k⟩ := travel law g path
    obtain ⟨_,w,j⟩ := closeEmpty law k rfl
    have eq : Cycle.result (config s r l) = LogProof.readTape r := by cases r <;> rfl
    rw [eq]
    exact ⟨_,f.trans w,j⟩
  | some a =>
    obtain ⟨a,b,d⟩ := a
    rw [e,ROM.record] at q h
    have move := Events.advance b d (little (rename p a).val).reverse y r l z
    rw [List.reverse_reverse,List.append_assoc,← h] at move
    have path := Events.Trace.join (Events.locate r l q) move
    obtain ⟨_,f,k⟩ := travel law g path
    exact ⟨_,f,_,⟨a,Decision.newR b d r l,Decision.newL b d l,
      (Cycle.effect s a r l b d).symm,rfl⟩,k⟩

#print axioms Relay.Canopy.travel
#print axioms Relay.Canopy.closeEmpty
#print axioms Relay.Canopy.opened
#print axioms Relay.Canopy.descend
end Relay.Canopy
