import RelayTypedGraph

/- Concrete test fixture: a one-state table with no enabled instruction.
   On the framed inputs of the theorem it must return the entire packet. -/
namespace Relay.Echo
open Bare Assembly
open Blocks (Version)
open Syntax (Bits)
open Nat.Partrec (Code)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def table : Tape.TM 1 := fun _ _ => none
def identity (x : Bits) : Part Bits := Part.some x

theorem frozen (v : Tape.Cfg 1) (n : Nat) : Tape.trace table v n=v := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem halt (x w : Bits) :
    LogProof.Result table (Contract.input 0 (Standard.input x)) w ↔
      Parity.encoded identity x w := by
  have g : ∀ r : Bits,
      let u := Contract.input (0 : Fin 1) (Input.raw r)
      LogProof.readTape (u.a::u.right)=r := by
    intro r
    cases r with
    | nil => rfl
    | cons b r => exact Input.readRaw (b::r)
  constructor
  · rintro ⟨i,_,e⟩
    rw [frozen] at e
    exact ⟨x,Part.mem_some _,e.symm.trans (g _)⟩
  · rintro ⟨y,h,rfl⟩
    have e : y=x := (Part.mem_some_iff.mp h)
    subst y
    exact ⟨0,rfl,g _⟩

theorem law (v : Version) (h : Bank.Reads v) : Universal.realizes (Assembly.seed v table 0) identity := by
  have p := fun x => Assembly.tape v h table 0 (Standard.input x) (halt x)
  exact ⟨fun x => Stream.decoded (p x).2,
         fun x => ⟨(p x).1,(p x).2,Assembly.timing identity x _ (p x).1 (p x).2⟩⟩

theorem applied (v : Version) (h : Bank.Reads v) (c : Code) (x w : Bits) :
    (∃ i, Stream.read (Universal.seed v table 0 c x) i=Character.output w) ↔
      w=Universal.feed c x := by
  exact ((law v h).1 (Universal.feed c x) w).symm.trans Part.mem_some_iff

#print axioms Relay.Echo.frozen
#print axioms Relay.Echo.halt
#print axioms Relay.Echo.law
#print axioms Relay.Echo.applied
end Relay.Echo
