import RelayTaps

namespace Relay.Schedule
open Bare Ordinary Pace
open Rows (Row State rows enabled update)
open Blocks (Version)
open Bank (Reads Writes)
open Language (count)
set_option maxHeartbeats 2600000
set_option maxRecDepth 12288

def digit (b : Bool) : Nat := bif b then 2 else 1
def value (i : Row) : Nat := match i.note with | none => 0 | some b => digit b
def probes (r : List Row) := (r.map Rows.Row.probe).filter (fun n => n != 0)
def prefixOK (p : List Nat) : List Row → Bool
  | [] => true
  | i::r =>
    if i.probe = 0 then decide (p=3::List.replicate (value i) 2) && prefixOK p r
    else prefixOK (p++[i.probe]) r
theorem check : prefixOK [] rows = true ∧ probes rows = [3,2,2,2] := by decide
theorem frontier (p : List Nat) {i : Row} {r : List Row} (a : List Row)
    (d : prefixOK p (a++i::r) = true) (g : i.probe = 0) :
    p ++ probes a = 3::List.replicate (value i) 2 := by
  induction a generalizing p with
  | nil =>
    simp [prefixOK,g] at d
    simpa [probes] using d.1
  | cons j a ih =>
    rw [List.cons_append,prefixOK] at d
    by_cases h : j.probe=0
    · rw [ite_eq_left h] at d
      simpa [probes,h] using ih p (Bool.and_eq_true_iff.mp d).2
    · rw [ite_eq_right h] at d
      simpa [probes,h] using ih (p++[j.probe]) d

/- This part stops before a possible last short probe. -/
inductive It : Nat → List Nat → Nat → List Nat → Nat → Prop where
  | nil {c} : c < 3 → It c [] c [] 0
  | more {c b t u v n} : c < 3 → It (count c t) u b v n →
      It c (t::u) b (bill c t ++ v) (1+n)

variable {v : Version} {s u : State} {z : Tree} {a b rest : List Row}
  {c f n : Nat} {os : List Nat}

theorem It.start {w} (k : It c w f os n) : c < 3 := by
  cases k <;> assumption
theorem It.stop {w} (k : It c w f os n) : f < 3 := by
  induction k <;> assumption
theorem It.uncons {r j} (k : It c (j::r) f os n) :
    ∃ o m, It (count c j) r f o m ∧ os=bill c j ++ o ∧ n=1+m := by
  cases k with
  | more _ t => exact ⟨_,_,t,rfl,rfl⟩

theorem standard (c : Nat) (h : c < 3) (n : Nat) (f : n < 3) :
    It c (3::List.replicate n 2) n (due c) (1+n) := by
  have g : n=0 ∨ n=1 ∨ n=2 := by omega
  rw [← List.append_nil (due c)]
  rcases g with rfl|rfl|rfl
  · exact .more (t:=3) h (.nil (show 0 < 3 by decide))
  · exact .more (t:=3) h (.more (t:=2) (show 0 < 3 by decide) (.nil (show 1 < 3 by decide)))
  · exact .more (t:=3) h (.more (t:=2) (show 0 < 3 by decide) (.more (t:=2) (show 1 < 3 by decide) (.nil (show 2 < 3 by decide))))

variable (query : Reads v) (edit : Writes v)
include query edit

theorem bypass (cut : rows = a ++ b ++ rest) (off : ∀ i ∈ b, enabled i s = false)
    (mem : Mem v s z) (k : It c (probes b) f os n) :
    ∃ y, Mem v s y ∧ Span 7 7 (body v (b++rest) z) (body v rest y) c f os n := by
  induction b generalizing z c a os n with
  | nil =>
    change It c [] f os n at k
    cases k with
    | nil h => exact ⟨z,mem,quiet (.refl _ _) (by omega)⟩
  | cons i b ih =>
    have pos : rows = a ++ i::(b++rest) := by simpa [List.append_assoc] using cut
    have next : rows = (a++[i]) ++ b ++ rest := by simpa [List.append_assoc] using pos
    have tail : ∀ j ∈ b, enabled j s = false := fun j e => off j (List.mem_cons_of_mem _ e)
    by_cases g : i.probe = 0
    · obtain ⟨z',j,d⟩ := miss query edit pos mem g (off i (by simp))
      have w : probes (i::b) = probes b := by simp [probes,g]
      rw [w] at k
      obtain ⟨y,h,p⟩ := ih next tail j k
      exact ⟨y,h,Span.before d (Nat.ne_of_lt k.start) p⟩
    · have h : i ∈ rows := by rw [pos]; simp
      obtain ⟨z',j,d⟩ := Taps.probeRow (rest:=b++rest) h g k.start mem
      have w : probes (i::b) = i.probe::probes b := by simp [probes,g]
      rw [w] at k
      obtain ⟨o,m,l,rfl,rfl⟩ := k.uncons
      obtain ⟨y,u,p⟩ := ih next tail j l
      exact ⟨y,u,d.trans p⟩

theorem step {j} (mem : Mem v s z) (h : c < 3) (e : Rows.step s = some (j,u)) :
    ∃ y f, Mem v u y ∧ f < 3 ∧
      Span 7 7 (body v rows z) (body v rows y) c f (due c) 1 ∧
      s.out.map digit ++ due f = u.out.map digit := by
  obtain ⟨a,i,t,w,r,d,off,on,edge,ok,_,rfl⟩ := Rows.first e
  have q : prefixOK [] (a++i::t) = true := by rw [← d]; exact check.1
  have f : probes a = 3::List.replicate (value i) 2 := frontier [] a q (Rows.guard on).2.1
  have m : value i < 3 := by
    unfold value
    cases i.note with
    | none => decide
    | some b => cases b <;> decide
  have k := standard c h (value i) m
  rw [← f] at k
  have b : rows = ([] ++ a) ++ i::t := d
  obtain ⟨x,g,h'⟩ := bypass query edit b off mem k
  obtain ⟨y,l,p⟩ := hit query edit d g on edge ok
  refine ⟨y,value i,l,m,?_,?_⟩
  · rw [← d] at h'
    exact (h'.after (Nat.ne_of_lt m) p).weaken (by omega)
  · simp only [value,update]
    cases i.note with
    | none => simp [due]
    | some b => cases b <;> simp [due,digit]

def last : Row := ⟨61,.probe,0,[],0,none,2⟩
omit query edit in
theorem boundary : rows = rows.take 46 ++ [last] ∧ probes (rows.take 46) = [3,2,2] := by
  exact ⟨rfl,rfl⟩
theorem stop (mem : Mem v s z) (h : c < 3) (e : s.pc = .stop) :
    ∃ y, Span 7 7 (body v rows z) (body v [] y) c 3 (due c ++ [3]) 4 := by
  have d : rows = ([] ++ rows.take 46) ++ [last] := boundary.1
  have off : ∀ i ∈ rows.take 46, enabled i s = false :=
    fun i m => Rows.stopDisabled e i (List.mem_of_mem_take m)
  have k := standard c h 2 (by decide)
  rw [show 3::List.replicate 2 2=probes (rows.take 46) from boundary.2.symm] at k
  obtain ⟨x,g,p⟩ := bypass query edit d off mem k
  have u : last ∈ rows := by rw [boundary.1]; simp
  obtain ⟨y,_,r⟩ := Taps.probeRow (rest:=[]) (c:=2) u (by decide) (by decide) g
  rw [← boundary.1] at p
  exact ⟨y,p.trans r⟩

#print axioms Relay.Schedule.check
#print axioms Relay.Schedule.frontier
#print axioms Relay.Schedule.standard
#print axioms Relay.Schedule.bypass
#print axioms Relay.Schedule.step
#print axioms Relay.Schedule.boundary
#print axioms Relay.Schedule.stop
end Relay.Schedule
