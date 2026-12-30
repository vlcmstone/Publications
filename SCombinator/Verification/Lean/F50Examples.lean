import F50Bank

/- Source-level witnesses. No H clock, step bound or measured timeout is
   used to rule out an answer on 100. -/
namespace Fixed50.Examples
open Relay Tape

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def retired : TM 1 := fun _ _ => none
def right : TM 1 := fun _ b => if b then none else some (0,true,true)
def flip : TM 2 := fun q b =>
  if q.val=0 then (if b then none else some (1,true,true)) else some (0,!b,false)
def reread : TM 2 := fun q b =>
  if q.val=0 then (if b then some (1,false,false) else none)
  else if b then none else some (1,false,true)
def record := file 0 (Blocks.twin reread)
def raw (b c : Bool) : Word := [true,b,c]

theorem bytes : record = [true,true,false,false,false,false,false,true,true,false,false,false,false,false,true,true,false,false,false,true,false,true,true,false,false,false,true,false,true,true,true,true] := by
  rfl'
theorem width (b c : Bool) : (channel record (raw b c)).length = 68 := by
  rw [lengthChannel,bytes]
  rfl
theorem tiny : LogProof.Result retired (Contract.input 0 []) [] ∧
    LogProof.Result retired (Contract.input 0 [true,false]) [false] ∧
    LogProof.Result right (Contract.input 0 [false,true,true]) [true] :=
  ⟨⟨0,rfl,rfl⟩,⟨0,rfl,rfl⟩,⟨1,rfl,rfl⟩⟩
theorem negate (b : Bool) : LogProof.Result flip (Contract.input 0 [false,b]) [!b] := by
  cases b <;> exact ⟨2,rfl,rfl⟩

theorem crossing (b c : Bool) :
    trace reread (Contract.input 0 (raw b c)) 2 = ⟨1,false,[false],[b,c]⟩ := rfl
theorem endAtThree (b : Bool) :
    trace reread (Contract.input 0 (raw true b)) 3 = ⟨1,true,[false,false],[b]⟩ ∧
      LogProof.Result reread (Contract.input 0 (raw true b)) [b] := ⟨rfl,⟨3,rfl,rfl⟩⟩

def blank (v : Cfg 2) := v.q=1 ∧ v.a=false ∧ ∀ b ∈ v.right, b=false
theorem permanent {v : Cfg 2} (h : blank v) : blank (next reread v) := by
  obtain ⟨q,a,l,r⟩ := v
  change q=1 ∧ a=false ∧ (∀ b ∈ r, b=false) at h
  obtain ⟨rfl,rfl,d⟩ := h
  cases r with
  | nil => exact ⟨rfl,rfl,by change ∀ b ∈ ([] : Word), b=false; simp⟩
  | cons b r =>
    have e := d b (by simp)
    subst b
    exact ⟨rfl,rfl,fun x k => d x (List.mem_cons_of_mem _ k)⟩

theorem always {v : Cfg 2} (h : blank v) (i : Nat) :
    blank (trace reread v i) := by
  induction i generalizing v with
  | zero => exact h
  | succ i ih => exact ih (permanent h)
theorem noStop (i : Nat) :
    let v := trace reread (Contract.input 0 (raw false false)) i
    reread v.q v.a ≠ none := by
  cases i with
  | zero => decide
  | succ i =>
    have h : blank (next reread (Contract.input 0 (raw false false))) :=
      ⟨rfl,rfl,by change ∀ b ∈ [false,false,false], b=false; simp⟩
    obtain ⟨g,f,_⟩ := always h i
    dsimp only [trace]
    rw [g,f]
    decide
theorem divergent : ¬∃ w, LogProof.Result reread (Contract.input 0 (raw false false)) w := by
  rintro ⟨_,i,h,_⟩
  exact noStop i h

#print axioms Fixed50.Examples.bytes
#print axioms Fixed50.Examples.width
#print axioms Fixed50.Examples.tiny
#print axioms Fixed50.Examples.negate
#print axioms Fixed50.Examples.crossing
#print axioms Fixed50.Examples.endAtThree
#print axioms Fixed50.Examples.permanent
#print axioms Fixed50.Examples.always
#print axioms Fixed50.Examples.noStop
#print axioms Fixed50.Examples.divergent
end Fixed50.Examples
