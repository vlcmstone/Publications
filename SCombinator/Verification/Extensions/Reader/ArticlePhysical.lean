import ArticleTransfer
import ArticleTable

/- Appendix E. Specialization to the concrete packed slots. The external
   agreement of this input data with the hexadecimal file is checked by
   independent decoding and round-trip encoding, separately from this proof. -/
namespace ArticlePhysical
open Bare Fixed50 Fixed50.Physical Relay ArticleTable
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
noncomputable section

def instruction (k : Nat) : Option (Fin 828 × Bool × Bool) :=
  if k=0 then none else
    some (⟨((k-1)/4)%828, Nat.mod_lt _ (by decide)⟩,
      decide ((k-1)/2%2 = 1), decide ((k-1)%2 = 1))

def machine : Tape.TM 828 := fun q b =>
  instruction (slot (2*q.val + b.toNat))

theorem absent (q : Fin 828) (b : Bool) :
    machine q b = none ↔ slot (2*q.val+b.toNat)=0 := by
  simp [machine,instruction]

theorem read (q t : Fin 828) (b w d : Bool)
    (h : slotMatches q.val b.toNat w.toNat d.toNat t.val = true) :
    machine q b = some (t,w,d) := by
  have g : slot (2*q.val+b.toNat) = 1+4*t.val+2*w.toNat+d.toNat :=
    of_decide_eq_true h
  rw [machine, g, instruction, ite_eq_right (by omega)]
  have l := t.isLt
  have r : ((1+4*t.val+2*w.toNat+d.toNat-1)/4)%828=t.val := by
    cases w <;> cases d <;> simp [Bool.toNat] <;> omega
  have a : (⟨((1+4*t.val+2*w.toNat+d.toNat-1)/4)%828, Nat.mod_lt _ (by decide)⟩ : Fin 828)=t :=
    Fin.ext r
  rw [a]
  cases w <;> cases d <;> simp [Bool.toNat] <;> omega

def digits : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,q => if q=0 then 0 else digits k (q/2)+1

theorem digits_spec (k q : Nat) (h : q < 2^k) :
    (ROM.little q).length = digits k q := by
  induction k generalizing q with
  | zero =>
    have : q=0 := by simpa using h
    subst q
    rw [ROM.little,ite_eq_left rfl]; rfl
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rw [ROM.little,digits]
    by_cases hz : q=0
    · rw [ite_eq_left hz,ite_eq_left hz]; rfl
    · rw [ite_eq_right hz,ite_eq_right hz,List.length_cons,ih _ (by omega)]

def weight (k : Nat) := if k=0 then 0 else 2+digits 10 (((k-1)/4)%828)
theorem zeroRename (s : Fin 828) : ROM.rename 0 s = s := by
  have e : ROM.zero (0 : Fin 828) = 0 := rfl
  by_cases h : s=0
  · subst s; rw [ROM.rename,ite_eq_left rfl,e]
  · rw [ROM.rename,ite_eq_right h,e,ite_eq_right h]

theorem cellWeight (k : Nat) :
    (Source.bits (Source.cell (0 : Fin 828) (instruction k))).length = weight k := by
  rw [Source.spell,instruction,weight]
  by_cases h : k=0
  · rw [ite_eq_left h,ite_eq_left h]; rfl
  · rw [ite_eq_right h,ite_eq_right h,ROM.record,zeroRename,List.length_cons,
      List.length_cons,List.length_reverse,digits_spec 10 _ (by change _ < 1024; omega)]
    change digits 10 (((k-1)/4)%828) + 1 + 1 = 2 + digits 10 (((k-1)/4)%828)
    omega

theorem massAt (i : Fin 1656) :
    (Source.bits (Source.instr 0 machine i)).length = weight (slot i.val) := by
  unfold Source.instr
  dsimp only
  rw [zeroRename,machine,cellWeight]
  have h : 2*(i.val/2) + (decide (i.val%2=1)).toNat = i.val := by
    by_cases e : i.val%2=1 <;> simp [e] <;> omega
  rw [h]

def total (start : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total start n + weight (slot (start+n))

theorem splitTotal (a m n : Nat) :
    total a (m+n) = total a m + total (a+m) n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [← Nat.add_assoc, total, ih, total, Nat.add_assoc a m, Nat.add_assoc]

theorem byRows (a n : Nat) (b : Fin n → Source.Cell)
    (h : ∀ i, (Source.bits (b i)).length = weight (slot (a+i.val))) :
    Source.mass (List.ofFn b) = total a n := by
  induction n generalizing a with
  | zero => simp [Source.mass,total]
  | succ n ih =>
    rw [List.ofFn_succ]
    have hn : ∀ i : Fin n, (Source.bits (b i.succ)).length =
        weight (slot (a+1+i.val)) := by
      intro i
      rw [h]
      have e : a+i.succ.val = a+1+i.val := by simp only [Fin.val_succ]; omega
      rw [e]
    have r := ih (a+1) _ hn
    have e : total a (n+1) = total a 1 + total (a+1) n := by
      rw [Nat.add_comm n 1,splitTotal]
    rw [e]
    change (Source.bits (b 0)).length + Source.mass (List.ofFn (fun i : Fin n => b i.succ)) = _
    rw [r,h]
    simp [total]

theorem packedMass : total 0 1656 = 15810 := by decide +kernel

theorem physicalFile : (file 0 (Blocks.twin machine)).length = 66552 := by
  have h := byRows 0 1656 (Source.instr 0 machine) (by
    intro i; rw [Nat.zero_add]; exact massAt i)
  rw [Source.programLength,Source.listing,h,packedMass]

theorem seedSize (v x : Word) :
    SizeH.nodes (Single.startTree machine v x) = 87619557 + 33696*v.length + 16848*x.length ∧
    height (Single.startTree machine v x) = 3999897 + 1560*v.length + 780*x.length :=
  Single.dimensions machine physicalFile v x
end
end ArticlePhysical
#print axioms ArticlePhysical.read
#print axioms ArticlePhysical.absent
#print axioms ArticlePhysical.physicalFile
#print axioms ArticlePhysical.seedSize
