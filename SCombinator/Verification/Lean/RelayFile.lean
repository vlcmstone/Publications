import RelayBorrow
import Tape

namespace Relay.ROM
open Search
variable {n : Nat}
abbrev Machine (n : Nat) := Bool → Tape.TM n
def zero (p : Fin n) : Fin n := ⟨0,Nat.lt_of_le_of_lt (Nat.zero_le p.val) p.isLt⟩
def rename (p s : Fin n) := if s=p then zero p else if s=zero p then p else s
theorem swap (p s : Fin n) : rename p (rename p s) = s := by
  by_cases a : s=p
  · subst s; by_cases b : zero p=p <;> simp [rename,b]
  by_cases b : s=zero p
  · subst s; simp [rename,a]
  simp [rename,a,b]

def little (k : Nat) : Bits :=
  if k=0 then [] else decide (k%2=1) :: little (k/2)
termination_by k
decreasing_by omega
theorem value (k : Nat) : val (little k)=k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [little]
    split
    · simp [val, *]
    · have h := ih (k/2) (by omega)
      by_cases a : k%2=1 <;> simp [a,val,h] <;> omega
def record (p : Fin n) : Option (Fin n × Bool × Bool) → Bits
  | none => []
  | some (s,w,d) => w :: d :: (little (rename p s).val).reverse
def index (p s : Fin n) (b i : Bool) := 4*(rename p s).val + 2*b.toNat + i.toNat
theorem valid (p s : Fin n) (b i : Bool) : index p s b i < 4*n :=
  within (rename p s).isLt b i
def entry (p : Fin n) (T : Machine n) (k : Fin (4*n)) : Bits :=
  let s : Fin n := ⟨k.val/4,by have := k.isLt; omega⟩
  record p (T (decide (k.val%2=1)) (rename p s) (decide (k.val/2%2=1)))
def table (p : Fin n) (T : Machine n) := List.ofFn (entry p T)

theorem read (p s : Fin n) (T : Machine n) (b i : Bool) :
    entry p T ⟨index p s b i,valid p s b i⟩ = record p (T i s b) := by
  have a : index p s b i / 4 = (rename p s).val := by
    cases b <;> cases i <;> simp [index,Bool.toNat] <;> omega
  have d : decide (index p s b i % 2=1) = i := by
    cases b <;> cases i <;> simp [index,Bool.toNat] <;> omega
  have e : decide (index p s b i / 2 % 2=1) = b := by
    cases b <;> cases i <;> simp [index,Bool.toNat] <;> omega
  have r : (⟨index p s b i / 4,by have := valid p s b i; omega⟩ : Fin n) =
      rename p s := Fin.ext a
  unfold entry
  dsimp only
  rw [d,e,r,swap]

theorem cut (p s : Fin n) (T : Machine n) (b i : Bool) (trailer : Bits) :
    ∃ (before : List Bits) (after : Bits),
      before.length=index p s b i ∧
      file (table p T) ++ trailer = file before ++ (pack (record p (T i s b)) ++ after) := by
  let k := index p s b i
  have v : k < (table p T).length := by simpa [table,k] using valid p s b i
  have g : (table p T)[k] = record p (T i s b) := by
    exact (List.getElem_ofFn (f:=entry p T) (i:=k) v).trans (read p s T b i)
  have h := List.take_append_drop k (table p T)
  rw [List.drop_eq_getElem_cons v,g] at h
  refine ⟨(table p T).take k, file ((table p T).drop (k+1)) ++ trailer,?_,?_⟩
  · rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt v)]
  · have j := congrArg (fun l => file l ++ trailer) h.symm
    simpa [file,List.flatMap_append,List.append_assoc] using j

theorem locate (p s : Fin n) (T : Machine n) (b i : Bool) (trailer : Bits) :
    let data := file (table p T) ++ trailer
    ∃ y x, data = y.reverse ++ (pack (record p (T i s b)) ++ x) ∧
      Walk (state .dec [] (i::b::little (rename p s).val) data)
        (state .choose y [] (pack (record p (T i s b)) ++ x)) := by
  intro data
  obtain ⟨l,x,h,r⟩ := cut p s T b i trailer
  refine ⟨(file l).reverse,x,by rw [List.reverse_reverse]; exact r,?_⟩
  unfold data
  rw [r]
  apply select
  rw [value]
  exact h

#print axioms Relay.ROM.swap
#print axioms Relay.ROM.value
#print axioms Relay.ROM.read
#print axioms Relay.ROM.cut
#print axioms Relay.ROM.locate
end Relay.ROM
