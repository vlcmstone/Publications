import F50Load
import RelayDomain

/- A file contains the renamed table. There is no way to recover the
   original numbering of its states from the file alone. -/
namespace Fixed50.Numbering
open Relay
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {n : Nat}

def records : Word → Nat
  | [] => 0
  | [false] => 0
  | true::r => records r + 1
  | false::_::r => records r

theorem packed (b r : Word) : records (Search.pack b ++ r) = records r + 1 := by
  induction b with
  | nil => rfl
  | cons a b ih =>
    change records (false::a::(Search.pack b ++ r)) = _
    rw [records,ih]
theorem counted (rs : List Word) : records (Search.file rs) = rs.length := by
  unfold Search.file
  induction rs with
  | nil => rfl
  | cons a rs ih => rw [List.flatMap_cons,packed,ih,List.length_cons]
theorem size (p : Fin n) (M : ROM.Machine n) : records (file p M) = 4*n := by
  rw [file,Cycle.image,List.append_nil,counted,ROM.table,List.length_ofFn]

def turn (p : Fin n) (e : Fin n × Bool × Bool) := (ROM.rename p e.1,e.2)
def normalized (p : Fin n) (M : ROM.Machine n) : ROM.Machine n :=
  fun i q b => (M i (ROM.rename p q) b).map (turn p)
def cfg (p : Fin n) (c : Tape.Cfg n) : Tape.Cfg n :=
  ⟨ROM.rename p c.q,c.a,c.left,c.right⟩
def label (p : Fin n) (l : Look.Label n) : Look.Label n := (cfg p l.1,l.2)

theorem origin (p : Fin n) (z : Word) :
    cfg p (Contract.input p z) = Contract.input (ROM.zero p) z := by
  simp [cfg,Contract.input,ROM.rename]
theorem neutral (p q : Fin n) : ROM.rename (ROM.zero p) q=q := by
  change (if q=ROM.zero p then ROM.zero p else if q=ROM.zero p then ROM.zero p else q)=q
  by_cases e : q=ROM.zero p <;> simp [e]
theorem transform (p : Fin n) (v : Option (Fin n × Bool × Bool)) :
    ROM.record (ROM.zero p) (v.map (turn p)) = ROM.record p v := by
  cases v with
  | none => rfl
  | some e => rcases e with ⟨q,b,d⟩; simp [ROM.record,turn,neutral]
theorem serialized (p : Fin n) (M : ROM.Machine n) :
    file (ROM.zero p) (normalized p M) = file p M := by
  have g : ROM.entry (ROM.zero p) (normalized p M) = ROM.entry p M := by
    funext k
    unfold ROM.entry
    dsimp only
    rw [neutral,normalized,transform]
  simp only [file,Cycle.image,ROM.table,g]
theorem move (p q : Fin n) (c : Tape.Cfg n) (b d : Bool) :
    Tape.move (cfg p c) (ROM.rename p q) b d = cfg p (Tape.move c q b d) := by
  cases d <;> rfl
theorem simulation (p : Fin n) (M : ROM.Machine n) (s : Word) (c : Tape.Cfg n) :
    Forest.source (normalized p M) s (cfg p c) = (Forest.source M s c).map (label p) := by
  induction s generalizing c with
  | nil => rfl
  | cons i s ih =>
    have h : normalized p M i (cfg p c).q (cfg p c).a = (M i c.q c.a).map (turn p) := by
      simp only [normalized,cfg,ROM.swap]
    rw [Forest.source.eq_def,Forest.source.eq_def M]
    dsimp only
    rw [h]
    cases e : M i c.q c.a with
    | none => cases s <;> rfl
    | some a =>
      obtain ⟨q,b,d⟩ := a
      change Forest.source _ s (Tape.move (cfg p c) (ROM.rename p q) b d) =
        (Forest.source M s (Tape.move c q b d)).map (label p)
      rw [move,ih]
theorem atRoot (p : Fin n) (M : ROM.Machine n) (s w : Word) :
    Forest.source (normalized p M) s (Contract.input (ROM.zero p) w) =
      (Forest.source M s (Contract.input p w)).map (label p) := by
  rw [← origin p w,simulation]

#print axioms Fixed50.Numbering.packed
#print axioms Fixed50.Numbering.counted
#print axioms Fixed50.Numbering.size
#print axioms Fixed50.Numbering.serialized
#print axioms Fixed50.Numbering.simulation
#print axioms Fixed50.Numbering.atRoot
end Fixed50.Numbering
