import F50CellStream

/- Two readings of the same raw tape. The early reader can be ahead
   of the complete-cell reader by exactly the bit in the holding state. -/
namespace Fixed50.CellLag
open Bare Relay
open Fixed50.CellReader (Mode fire send post)
open Fixed50.CellReader.Mode
open Relay.Schedule (digit)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def position : Mode → Fin 39
  | seek i => ⟨29-i.val,by omega⟩
  | hold i _ => ⟨38-i.val,by omega⟩

def due : Mode → Word
  | seek _ => []
  | hold _ b => [b]

def takeNow (q : Mode) (b : Bool) : Word :=
  if (position q).val=29 then [b] else []

theorem tick (q : Mode) (b : Bool) :
    position (fire q b).1 = Stream.advance (position q) := by
  apply Fin.ext
  rw [← Signal.phaseEq]
  match q with
  | seek ⟨0,_⟩ => rfl
  | hold ⟨0,_⟩ _ => rfl
  | seek ⟨i+1,h⟩ =>
    change 29-i=Signal.phase (29-(i+1))
    unfold Signal.phase
    split <;> omega
  | hold ⟨i+1,h⟩ _ =>
    change 38-i=Signal.phase (38-(i+1))
    unfold Signal.phase
    split <;> omega

theorem deposit (q : Mode) (b : Bool) :
    due q ++ takeNow q b=(fire q b).2 ++ due (fire q b).1 := by
  match q with
  | seek ⟨0,_⟩ => rfl
  | hold ⟨0,_⟩ _ => rfl
  | seek ⟨i+1,h⟩ =>
    have u : 29-(i+1)≠29 := by omega
    rw [takeNow,ite_eq_right (show (position (seek ⟨i+1,h⟩)).val≠29 from u)]; rfl
  | hold ⟨i+1,h⟩ a =>
    have u : 38-(i+1)≠29 := by omega
    rw [takeNow,ite_eq_right (show (position (hold ⟨i+1,h⟩ a)).val≠29 from u)]; rfl

theorem letter (q : Mode) (b : Bool) (z : List Nat) :
    Stream.strip (position q) (digit b :: z) =
    (takeNow q b).map digit ++ Stream.strip (position (fire q b).1) z := by
  have u : digit b ≠ 3 := by cases b <;> decide
  rw [tick,Stream.strip,ite_eq_right u,takeNow]
  by_cases h : (position q).val=29 <;> simp only [h,ite_true,ite_false,List.map_cons,
    List.map_nil,List.nil_append,List.cons_append]

theorem balance (q : Mode) (w : Word) :
    (due q).map digit ++ Stream.strip (position q) (w.map digit ++ [3]) =
      Character.output (send fire q w ++ due (post fire q w)) := by
  induction w generalizing q with
  | nil => rfl
  | cons b w h =>
    rw [List.map_cons,List.cons_append,letter,← List.append_assoc,← List.map_append,
        deposit,List.map_append,List.append_assoc,h,send,CellReader.post]
    simp only [Character.output,List.map_append,List.append_assoc]

def rest (w : Word) := due (post fire CellReader.first w)
theorem reading (w : Word) :
    Stream.strip 0 (w.map digit ++ [3])=Character.output (Standard.out w ++ rest w) := by
  rw [← CellReader.exactTape]
  exact balance CellReader.first w

def phase (n : Nat) : Nat := if n<26 then n else 26 + (n-26)%13

theorem successor (n : Nat) : Signal.phase (phase n)=phase (n+1) := by
  by_cases h : n < 26
  · have u : phase n=n := ite_eq_left h
    rw [u,Signal.phase,ite_eq_left (show n ≤ 37 by omega),phase]
    split <;> omega
  · have u : phase n=26+(n-26)%13 := ite_eq_right h
    have v : phase (n+1)=26+(n+1-26)%13 := ite_eq_right (by omega)
    rw [u,v,Signal.phase]
    split <;> omega

theorem count (q : Mode) (w : Word) (n : Nat) (p : (position q).val=phase n) :
    (position (post fire q w)).val = phase (n+w.length) := by
  induction w generalizing q n with
  | nil => exact p
  | cons b w h =>
    rw [CellReader.post,List.length_cons,show n+(w.length+1)=n+1+w.length by omega]
    apply h
    rw [tick,← Signal.phaseEq,p,successor]

theorem empty (w : Word) : rest w=[] ↔ (w.length-26)%13<4 := by
  have k := count CellReader.first w 0 rfl
  rw [Nat.zero_add] at k
  unfold rest
  cases h : post fire CellReader.first w with
  | seek i =>
    rw [h] at k
    change 29-i.val=phase w.length at k
    unfold phase at k
    have u : (w.length-26)%13<4 := by split at k <;> omega
    exact ⟨fun _ => u,fun _ => rfl⟩
  | hold i b =>
    rw [h] at k
    change 38-i.val=phase w.length at k
    unfold phase at k
    have d := i.isLt
    have u : ¬(w.length-26)%13<4 := by split at k <;> omega
    exact ⟨fun e => (List.cons_ne_nil b [] e).elim,fun e => (u e).elim⟩

theorem threshold (w : Word) :
    Character.decode (Stream.strip 0 (w.map digit ++ [3]))=some (Standard.out w) ↔
      (w.length-26)%13<4 := by
  rw [reading,← empty]
  have k (z : Word) : Character.decode (Character.output z)=some z :=
    (Character.checked _ _).mpr rfl
  rw [k,Option.some.injEq]
  constructor
  · intro h
    exact List.append_cancel_left (show Standard.out w ++ rest w = Standard.out w ++ [] by
      rw [List.append_nil,h])
  · intro h
    rw [h,List.append_nil]

theorem pointwise {a : Tree} {w : Word} {j i : Nat}
    (h : RawTime.At a w j) (e : j≤i) :
    Observable.read (Observable.state a i)=Observable.decodeBits (Observable.bits a i) ↔
      (w.length-26)%13<4 := by
  obtain ⟨d,k⟩ := RawTime.decoders h i e
  rw [Observable.online] at k
  rw [d,Observable.decodeBits,k,eq_comm]
  exact threshold w

theorem pendingFree {a : Tree} {i : Nat} (h : 3 ∉ RawTime.raw a i) :
    Observable.decodeBits (Observable.bits a i)=none := by
  apply Observable.silent
  change 3 ∉ Stream.strip 0 (RawTime.raw a i)
  exact fun v => h ((Stream.alarm _ _).mp v)

/-- Exact agreement criterion, including the case of no answer. -/
theorem everywhere {a : Tree} {R : Word → Prop}
    (b : JointGraph.Both a R) (s : Numeric.sync a R) :
    (∀ i, Observable.read (Observable.state a i)=Observable.decodeBits (Observable.bits a i)) ↔
      ∀ w, R w → (w.length-26)%13<4 := by
  constructor
  · intro d w e
    obtain ⟨j,h⟩ := RawTime.signal b s e
    exact (pointwise h (Nat.le_refl j)).mp (d j)
  · intro d i
    by_cases v : ∃ w, R w
    · obtain ⟨w,e⟩ := v
      obtain ⟨j,h⟩ := RawTime.signal b s e
      rcases Nat.lt_or_ge i j with u|u
      · obtain ⟨f,g⟩ := h.before i u
        exact ((Observable.absent _).mpr f).trans (pendingFree g).symm
      · exact (pointwise h u).mpr (d w e)
    · have p := Main.physical b
      have u := ((JointGraph.silent b v).2 _ (Free.path (Observable.trajectory p i).1)).1
      have z : 3 ∉ RawTime.raw a i := by
        rw [RawTime.actual p]
        exact fun m => s.2.2.2 v i (List.mem_filter.mp m).1
      exact ((Observable.absent _).mpr u).trans (pendingFree z).symm

theorem table {n : Nat} (q : Fin n) (M : ROM.Machine n) (z : Word) :
    let a := Physical.atInput q M z
    (∀ i, Observable.read (Observable.state a i)=Observable.decodeBits (Observable.bits a i)) ↔
    ∀ w, LogProof.Result (M false) (Contract.input q z) w → (w.length-26)%13<4 :=
  everywhere (R:=LogProof.Result (M false) (Contract.input q z))
    (Result.tape q M z (fun _ => Iff.rfl))
    (Coverage.onColumn Result.verified M q z (fun _ => Iff.rfl))

end

#print axioms Fixed50.CellLag.tick
#print axioms Fixed50.CellLag.deposit
#print axioms Fixed50.CellLag.letter
#print axioms Fixed50.CellLag.balance
#print axioms Fixed50.CellLag.reading
#print axioms Fixed50.CellLag.successor
#print axioms Fixed50.CellLag.count
#print axioms Fixed50.CellLag.empty
#print axioms Fixed50.CellLag.threshold
#print axioms Fixed50.CellLag.pointwise
#print axioms Fixed50.CellLag.pendingFree
#print axioms Fixed50.CellLag.everywhere
#print axioms Fixed50.CellLag.table
end Fixed50.CellLag
