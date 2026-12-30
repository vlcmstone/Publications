import F50Temporal

namespace Fixed50.Billing
open Bare Relay Temporal Boundaries Pace
open Relay.Schedule (It standard digit)
set_option maxHeartbeats 2600000
set_option maxRecDepth 12288

def value (i : Line) : Nat := match i.note with | none => 0 | some b => digit b
def probes (r : List Line) := (r.map Line.probe).filter (fun n => n != 0)
def prefixOK (p : List Nat) : List Line → Bool
  | [] => true
  | i::r =>
    if i.probe = 0 then decide (p=3::List.replicate (value i) 2) && prefixOK p r
    else prefixOK (p++[i.probe]) r
theorem check : prefixOK [] rows = true ∧ probes rows = [3,2,2,2] := by decide
theorem frontier (p : List Nat) {i : Line} {r : List Line} (a : List Line)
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

variable {s u : Config} {z : Tree} {a b rest : List Line}
  {c f n : Nat} {os : List Nat}

variable (query : Reads) (edit : Writes)
include query edit

theorem bypass (cut : rows = a ++ b ++ rest) (off : ∀ i ∈ b, enabled i s = false)
    (mem : Mem s z) (k : It c (probes b) f os n) :
    ∃ y, Mem s y ∧ Span 7 7 (body (b++rest) z) (body rest y) c f os n := by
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
      obtain ⟨z',j,d⟩ := probeRow (rest:=b++rest) h g k.start mem
      have w : probes (i::b) = i.probe::probes b := by simp [probes,g]
      rw [w] at k
      obtain ⟨o,m,l,rfl,rfl⟩ := k.uncons
      obtain ⟨y,u,p⟩ := ih next tail j l
      exact ⟨y,u,d.trans p⟩

theorem step {j} (mem : Mem s z) (h : c < 3) (e : Fixed50.step s = some (j,u)) :
    ∃ y f, Mem u y ∧ f < 3 ∧
      Span 7 7 (body rows z) (body rows y) c f (due c) 1 ∧
      s.out.map digit ++ due f = u.out.map digit := by
  obtain ⟨a,i,t,w,r,d,off,on,edge,ok,_,rfl⟩ := Fixed50.first e
  have q : prefixOK [] (a++i::t) = true := by rw [← d]; exact check.1
  have f : probes a = 3::List.replicate (value i) 2 := frontier [] a q (ordinary on)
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
  · rw [← Trial.output edge ok]
    change s.out.map digit ++ due (value i) =
      (match i.note with | none => s.out | some j => s.out++[j]).map digit
    unfold value
    cases i.note with
    | none => simp [due]
    | some b => cases b <;> simp [due,digit]

def last : Line := .old ⟨61,.probe,0,[],0,none,2⟩
omit query edit in
theorem boundary : rows = rows.take 49 ++ [last] ∧ probes (rows.take 49) = [3,2,2] := by
  exact ⟨rfl,rfl⟩
theorem stop {v : Rows.State} (mem : Mem (.run v) z) (h : c < 3) (e : v.pc = .stop) :
    ∃ y, Span 7 7 (body rows z) (body [] y) c 3 (due c ++ [3]) 4 := by
  have d : rows = ([] ++ rows.take 49) ++ [last] := boundary.1
  have off : ∀ i ∈ rows.take 49, enabled i (.run v) = false :=
    fun i m => Simulation.disabled e i (List.mem_of_mem_take m)
  have k := standard c h 2 (by decide)
  rw [show 3::List.replicate 2 2=probes (rows.take 49) from boundary.2.symm] at k
  obtain ⟨x,g,p⟩ := bypass query edit d off mem k
  have u : last ∈ rows := by rw [boundary.1]; simp
  obtain ⟨y,_,r⟩ := probeRow (rest:=[]) (c:=2) u (by decide) (by decide) g
  rw [← boundary.1] at p
  exact ⟨y,p.trans r⟩

#print axioms Fixed50.Billing.check
#print axioms Fixed50.Billing.frontier
#print axioms Fixed50.Billing.bypass
#print axioms Fixed50.Billing.step
#print axioms Fixed50.Billing.boundary
#print axioms Fixed50.Billing.stop
end Fixed50.Billing
