import LogLoad
namespace LogProof
open Tape
set_option maxHeartbeats 3000000
variable {n : Nat} {w : List Bool}
def readTape : List Bool → List Bool
 | true::b::r => b :: readTape r
 | [true] => [false]
 | _ => []
theorem framed (x r : List Bool) : readTape (ReadoutH.frame x ++ r) = x := by
 induction x <;> simp_all [ReadoutH.frame,readTape]

variable (T : TM n)
def Result (v : Cfg n) (w : List Bool) :=
 ∃ i, let c := trace T v i
      T c.q c.a = none ∧ readTape (c.a::c.right) = w
def src (q : Fin n) : Fin (n+2) := ⟨q.val,by omega⟩
def data (n : Nat) : Fin (n+2) := ⟨n,by omega⟩
def ctrl (n : Nat) : Fin (n+2) := ⟨n+1,by omega⟩
def scan (n : Nat) (a : Bool) : Option (Fin (n+2) × Bool × Bool) :=
 if a then some (data n,true,true) else none
def finish : TM (n+2) := fun j a =>
 if h : j.val<n then
   match T ⟨j.val,h⟩ a with
   | some (q,b,r) => some (src q,b,r)
   | none => scan n a
 else if j.val=n then some (ctrl n,a,true) else scan n a
def printer (n : Nat) : Print (n+2) := fun j a => if j.val=n then some a else none
def includeCfg (v : Cfg n) : Cfg (n+2) := ⟨src v.q,v.a,v.left,v.right⟩
theorem scanner (j : Fin (n+2)) (a : Bool) (l r : List Bool)
 (h : ∀ b, finish T j b = scan n b ∨ b ≠ a) (s : printer n j a = none) :
 Produces (finish T) (printer n) ⟨j,a,l,r⟩ (readTape (a::r)) := by
 have e := (h a).resolve_right (by simp)
 clear h
 cases r with
 | nil =>
   cases a with
   | false => exact .halt e
   | true =>
     have u := Produces.more (T:=finish T) (out:=printer n) (c:=⟨j,true,l,[]⟩) (w:=[false])
       (by simp [e,scan])
     simp only [s,next,e] at u
     apply u
     have z := Produces.more (T:=finish T) (out:=printer n) (c:=⟨data n,false,true::l,[]⟩) (w:=[]) (by simp [finish,data])
       (.halt (by simp [next,move,finish,data,ctrl,scan,top,show ¬ n+1<n by omega]))
     simp [printer,data] at z
     exact z
 | cons b r =>
   cases a with
   | false => exact .halt e
   | true =>
     have u := Produces.more (T:=finish T) (out:=printer n) (c:=⟨j,true,l,b::r⟩)
       (w:=b::readTape r) (by simp [e,scan])
     simp only [s,next,e] at u
     apply u
     have z := Produces.more (T:=finish T) (out:=printer n) (c:=⟨data n,b,true::l,r⟩)
       (w:=readTape r) (by simp [finish,data])
     simp only [next,show finish T (data n) b = some (ctrl n,b,true) by simp [finish,data]] at z
     simp [printer,data] at z
     apply z
     cases r with
     | nil => exact .halt (by simp [move,finish,ctrl,top,scan,show ¬ n+1<n by omega])
     | cons t ts => exact scanner (ctrl n) t (b::true::l) ts (by simp [finish,ctrl,show ¬ n+1<n by omega]) (by simp [printer,ctrl])
termination_by r.length

theorem normal (c : Cfg n) (h : T c.q c.a ≠ none) :
 finish T (src c.q) c.a ≠ none ∧ next (finish T) (includeCfg c) = includeCfg (next T c) := by
 cases e : T c.q c.a with
 | none => contradiction
 | some a =>
   obtain ⟨q,b,r⟩ := a
   cases r <;> simp [next,includeCfg,finish,src,e,move]

theorem back (v : Cfg n) (h : stops (finish T) (includeCfg v)) : stops T v := by
 obtain ⟨i,h⟩ := h
 induction i generalizing v with
 | zero =>
   by_cases e : T v.q v.a = none
   · exact ⟨0,e⟩
   exact ((normal T v e).1 h).elim
 | succ i ih =>
   by_cases e : T v.q v.a = none
   · exact ⟨0,e⟩
   simp only [trace,(normal T v e).2] at h
   exact (Loader.tick T v e).mpr (ih _ h)

theorem finalWord (v : Cfg n) (h : Result T v w) :
 Produces (finish T) (printer n) (includeCfg v) w := by
 obtain ⟨i,h⟩ := h
 change T (trace T v i).q (trace T v i).a = none ∧ readTape ((trace T v i).a::(trace T v i).right) = w at h
 induction i generalizing v with
 | zero =>
   change T v.q v.a = none ∧ readTape (v.a::v.right) = w at h
   rw [← h.2]
   apply scanner
   · intro b
     by_cases e : b = v.a
     · subst b; exact .inl (by simp [finish,src,h.1])
     exact .inr e
   · simp [printer,src,Nat.ne_of_lt v.q.isLt]
 | succ i ih =>
   by_cases e : T v.q v.a = none
   · have a : next T v = v := by simp [next,e]
     simp only [trace,a] at h
     exact ih _ h
   have b := Produces.more (T:=finish T) (out:=printer n) (c:=includeCfg v) (w:=w) (normal T v e).1
   rw [(normal T v e).2] at b
   simpa [includeCfg,printer,src,Nat.ne_of_lt v.q.isLt] using b (ih (next T v) h)
theorem scanned (v : Cfg n) :
 Produces (finish T) (printer n) (includeCfg v) w ↔ Result T v w := by
 refine ⟨fun g => ?_, finalWord T v⟩
 obtain ⟨i,e⟩ := back T v (finite g)
 have a : Result T v (readTape ((trace T v i).a::(trace T v i).right)) := ⟨i,e,rfl⟩
 rw [unique (forward g) (forward (finalWord T v a))]
 exact a
#print axioms scanned
end LogProof
