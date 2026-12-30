import LogMacro
namespace LogProof
open Tape Stride Stride.RM
set_option maxHeartbeats 3000000
variable {n k : Nat} {P : Program n k} {lab : Labels (n+n)} {a : Conf n k} {w v : List Bool}
theorem unique (g : Graph P lab a w) (h : Graph P lab a v) : w = v := by
 obtain ⟨i,⟨a1,b1⟩,rfl⟩ := g
 obtain ⟨j,⟨a2,b2⟩,rfl⟩ := h
 have eq : i = j := by
   rcases Nat.lt_trichotomy i j with l|l|l
   · exact (b2 i l a1).elim
   · exact l
   · exact (b1 j l a2).elim
 rw [eq]

theorem tickRM (P : Program n k) (a : Conf n k) (i : Nat) :
 RM.run P a (i+1) = RM.run P (step P a) i := by
 induction i with
 | zero => rfl
 | succ i ih => exact congrArg (step P) ih
theorem prefixRM (P : Program n k) (lab : Labels (n+n)) (a : Conf n k) (i : Nat) :
 emitted P lab a (i+1) = signal P lab a ++ emitted P lab (step P a) i := by
 induction i with
 | zero => simp [emitted,RM.run]
 | succ i ih => rw [emitted,ih,tickRM,List.append_assoc]; rfl

theorem prepend (h : P a.1 ≠ .halt) (g : Graph P lab (step P a) w) :
 Graph P lab a (signal P lab a ++ w) := by
 obtain ⟨i,⟨a1,b1⟩,rfl⟩ := g
 refine ⟨i+1,⟨by simp only [tickRM]; exact a1,?_⟩,prefixRM _ _ _ _⟩
 intro j lt
 cases j with
 | zero => exact h
 | succ j => simp only [tickRM]; exact b1 j (by omega)

abbrev Print (n : Nat) := Fin n → Bool → Option Bool
def marks (out : Print n) : Labels (size n+size n) := fun i =>
 let l := (labels n).get (label i)
 if l.2.2.2.val=0 then out l.1 l.2.2.1 else none
theorem markF (out : Print n) (i : Fin (size n)) :
 marks out (F i) = if ((labels n).get i).2.2.2.val=0 then
    out ((labels n).get i).1 ((labels n).get i).2.2.1 else none := by
 have b : label (F i) = i := by apply Fin.ext; simp [label,F]
 unfold marks
 rw [b]
theorem markZ (out : Print n) (i : Fin (size n)) : marks out (Z i) = marks out (F i) := by
 have b : label (Z i) = i := by apply Fin.ext; simp [label,Z,show ¬size n + i.val < size n by omega]
 rw [markF,marks,b]
theorem signalLabel (T : TM n) (out : Print n) (a : R n) (h : prog T a.1 ≠ .halt) :
 signal (prog T) (marks out) a = (marks out (F a.1)).toList := by
 unfold signal
 cases e : prog T a.1 with
 | halt => contradiction
 | inc => rfl
 | test => simp [markZ]

theorem silent {T : TM n} (out : Print n) {a b : R n} (s : Macro.Silent T a b)
 (g : Graph (prog T) (marks out) b w) : Graph (prog T) (marks out) a w := by
 induction s with
 | done => exact g
 | @more a b c e h _ ih =>
   have nh : prog T a.1 ≠ .halt := by
     unfold Macro.phase at h
     unfold prog instruction
     generalize (labels n).get a.1 = l at h ⊢
     obtain ⟨q,r,z,i⟩ := l
     change i.val ≠ 0 at h
     simp only
     split <;> first | contradiction | simp_all
   have y := ih g
   rw [← e] at y
   have z := prepend nh y
   unfold Macro.phase at h
   rw [signalLabel T out a nh,markF,ite_eq_right h] at z
   exact z

inductive Produces (T : TM n) (out : Print n) : Cfg n → List Bool → Prop where
 | halt {c} : T c.q c.a = none → Produces T out c []
 | more {c w} : T c.q c.a ≠ none → Produces T out (next T c) w →
     Produces T out c ((out c.q c.a).toList ++ w)
variable {T : TM n} {out : Print n} {c : Cfg n}
theorem forward (h : Produces T out c w) : Graph (prog T) (marks out) (boundary c) w := by
 induction h with
 | @halt c h => exact ⟨0,⟨(atHalt T c).mpr h,by simp⟩,rfl⟩
 | @more c w h _ ih =>
   have nh : prog T (boundary c).1 ≠ .halt := fun b => h ((atHalt T c).mp b)
   cases e : T c.q c.a with
   | none => contradiction
   | some t =>
     obtain ⟨q,x,r⟩ := t
     have z := prepend nh (silent out (Macro.macroStep T q r x c e) ih)
     rw [signalLabel T out _ nh,markF] at z
     simp only [boundary,entry,decode] at z ⊢
     exact z

theorem existsWord (out : Print n) (h : stops T c) : ∃ w, Produces T out c w := by
 obtain ⟨i,h⟩ := h
 induction i generalizing c with
 | zero => exact ⟨_,.halt h⟩
 | succ i ih =>
   by_cases e : T c.q c.a = none
   · exact ⟨_,.halt e⟩
   obtain ⟨w,u⟩ := ih (c:=next T c) h
   exact ⟨_,.more e u⟩
theorem tape : Graph (prog T) (marks out) (boundary c) w ↔ Produces T out c w := by
 refine ⟨fun g => ?_,forward⟩
 have h : Halts (prog T) (boundary c) := by
   obtain ⟨i,b,_⟩ := g
   exact ⟨i,b.1⟩
 obtain ⟨y,e⟩ := existsWord out (toTM c h)
 rw [unique g (forward e)]
 exact e
#print axioms tape
end LogProof
