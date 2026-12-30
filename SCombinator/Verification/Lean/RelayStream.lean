import RelayParity
import RelayCapacity

/- A fixed finite postprocessor for literal words. The 106-state reader
   itself emits the tape result. Silences are deleted without memory.
   The 39 phases skip the header and keep position 3 of each block. -/
namespace Relay.Stream
open Bare Compile Numeric Parity
open Blocks (Version)
open Schedule (digit)
open Pace (pay)
open LinearBridge (block literal introBits)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def advance (q : Fin 39) : Fin 39 :=
  if h : q.val+1 < 39 then ⟨q.val+1,h⟩ else 26

def strip : Fin 39 → List Nat → List Nat
  | _,[] => []
  | q,b::w => if b=3 then 3::strip q w
    else if q.val=29 then b::strip (advance q) w else strip (advance q) w

theorem alarm (q : Fin 39) (w : List Nat) : 3 ∈ strip q w ↔ 3 ∈ w := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    by_cases h : b=3
    · simp [strip,h]
    · have a := Ne.symm h
      by_cases k : q.val=29 <;> simp [strip,h,k,ih,a]

theorem header (u : List Nat) :
    strip 0 (introBits.map digit ++ u) = strip 26 u := by rfl'
theorem payload (b : Bool) (u : List Nat) :
    strip 26 ((block b).map digit ++ u) = digit b :: strip 26 u := by
  cases b <;> rfl'
theorem exactWord (y : Words) :
    strip 0 ((literal y).map digit ++ [3]) = y.map digit ++ [3] := by
  rw [literal,List.map_append,List.append_assoc,header]
  induction y with
  | nil => rfl
  | cons b y ih =>
    rw [List.flatMap_cons,List.map_append,List.append_assoc,payload,ih]
    rfl

def read (a : Tree) (i : Nat) :=
  strip 0 (pay (Capacity.scan Capacity.sizes.1 ⟨1,by decide⟩ (Witness.sample a i)))
theorem response (a : Tree) (i : Nat) : read a i = strip 0 (pay (observe a i)) := by
  rw [read,Capacity.fixed]
  rfl
theorem commit (a : Tree) (i : Nat) : 3 ∈ read a i ↔ 3 ∈ observe a i := by
  rw [response,alarm]
  exact ⟨fun h => (List.mem_filter.mp h).1,Emission.member⟩
theorem decoded {a : Tree} {f : Words →. Words} {x : Words} (g : sync a (encoded f x))
    (y : Words) : y ∈ f x ↔ ∃ j, read a j=y.map digit ++ [3] := by
  constructor
  · intro h
    obtain ⟨j,k⟩ := (g.2.1 _).mp ⟨y,h,rfl⟩
    exact ⟨j,by rw [response,k,exactWord]⟩
  · rintro ⟨i,e⟩
    have m : 3 ∈ observe a i := (commit a i).mp (by rw [e]; simp)
    by_cases h : ∃ w, encoded f x w
    · obtain ⟨w,r⟩ := h
      obtain ⟨j,_,_,_,p,k⟩ := g.2.2.1 w r
      obtain ⟨z,d,rfl⟩ := r
      have u : j ≤ i := Nat.le_of_not_gt fun t => p i t m
      rw [response,k i u,exactWord] at e
      have eq := (List.map_inj_right digitInj).mp (List.append_cancel_right e)
      exact eq ▸ d
    · exact (g.2.2.2 h i m).elim

theorem binary (f : Words →. Words) (h : Partrec f) :
    ∃ (n : ℕ) (T : Tape.TM n) (q : Fin n), ∀ (v : Version) x,
      let a := machine v (rom T q) (Standard.input x)
      (∀ y, y ∈ f x ↔ ∃ j, read a j=y.map digit ++ [3]) ∧
      (∀ y, y ∈ f x → ∃ j t, orbit a j=some t ∧ LeftmostH.iter a j=some t ∧
        BareEvent.flat t ∧ Beacon.On t ∧ Interfaces.stream t=literal y ∧
        (∀ i, i<j → 3 ∉ read a i) ∧ (∀ i, j≤i → read a i=y.map digit ++ [3])) ∧
      ((¬∃ y, y ∈ f x) → ∀ i, 3 ∉ read a i) := by
  obtain ⟨n,T,q,u⟩ := complete f h
  refine ⟨n,T,q,fun v x => ?_⟩
  obtain ⟨b,g,_⟩ := u v x
  refine ⟨decoded g,?_,?_⟩
  · intro y d
    obtain ⟨j,t,o,l,p,e,w,k,s⟩ := matched b g (w:=literal y) ⟨y,d,rfl⟩
    refine ⟨j,t,o,l,p,e,w,fun i a r => k i a ((commit _ _).mp r),fun i a => ?_⟩
    rw [response,s i a,exactWord]
  · intro no i r
    have e : ¬∃ w, encoded f x w := fun ⟨_,y,d,_⟩ => no ⟨y,d⟩
    exact g.2.2.2 e i ((commit _ _).mp r)
end

#print axioms Relay.Stream.alarm
#print axioms Relay.Stream.header
#print axioms Relay.Stream.payload
#print axioms Relay.Stream.exactWord
#print axioms Relay.Stream.commit
#print axioms Relay.Stream.decoded
#print axioms Relay.Stream.binary
end Relay.Stream
