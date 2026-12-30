import F50Quadratic

/- Count only genuinely executed instructions, stopping at the first
   absent transition. An arbitrary witness in LogProof.Result can
   include any number of stuttering steps after the stop. -/
namespace Fixed50.SourceClock
open Bare Relay Physical
open Relay.Decision (St)
open Fixed50.Price (Journey gain)
open Fixed50.Quadratic (fixed reserve charge)
open Fixed50.EndCost (signal)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {n k i : Nat} {q : Fin n} {T : Tape.TM n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {w z : Word} {a b : St}

def Stop (T : Tape.TM n) (c : Tape.Cfg n) (j : Nat) :=
  let v := Tape.trace T c j
  T v.q v.a = none
def First (T : Tape.TM n) (c : Tape.Cfg n) (k : Nat) (w : Word) : Prop :=
  Stop T c k ∧ (∀ j, j < k → ¬ Stop T c j) ∧ Cycle.result (Tape.trace T c k) = w

theorem unique {j : Nat} {v : Word} (h : First T c k w) (g : First T c j v) :
    k=j ∧ w=v := by
  have e : k=j := le_antisymm
    (Nat.le_of_not_gt (fun u => h.2.1 j u g.1)) (Nat.le_of_not_gt (fun u => g.2.1 k u h.1))
  subst j
  exact ⟨rfl,h.2.2.symm.trans g.2.2⟩

theorem remaining (d : T c.q c.a ≠ none) (g : First T (Tape.next T c) k w) :
    First T c (k+1) w := by
  refine ⟨g.1,?_,g.2.2⟩
  intro j u
  cases j with
  | zero => exact d
  | succ j => exact g.2.1 j (Nat.lt_of_succ_lt_succ u)

theorem turn (h : Cycle.Turn false a b) :
    ∃ js, 2+b.out.length ≤ js.length ∧ Journey (.run (Rows.embed a)) js (.run (Rows.embed b)) := by
  obtain ⟨s,y,x,d,w,u⟩ := h
  obtain ⟨j,v,m,l⟩ := Rows.enter d
  obtain ⟨ds,g⟩ := EndCost.path ((Rows.read a.r a.l w).trans (Rows.decidePath u))
  have p := (Quadratic.path 0 g).2.1
  change b.out.length ≤ 0 + ds.length at p
  refine ⟨j::8::ds,by simp only [List.length_cons];omega,.cons (u:=.run v) ?_ (.cons ?_ g)⟩
  · rw [continuation,m];rfl
  · rw [continuation,l];rfl

theorem clock (r : Cycle.Represents q (Cycle.image q M []) c a)
    (h : Cycle.Report a w) :
    ∃ (k : Nat) (js : List Nat) (b : Rows.State), First (M false) c k w ∧
      2*(k+1)+w.length ≤ js.length ∧ b.pc = Rows.Pc.stop ∧ b.out=w ∧
      Journey (.run (Rows.embed a)) js (.run b) := by
  induction h generalizing c with
  | @halt a b t d =>
    rcases Cycle.classify r t (.inr d) with ⟨e,_,v⟩|⟨_,u,_⟩
    · obtain ⟨js,k,p⟩ := turn t
      refine ⟨0,js,Rows.embed b,⟨e,by simp,v.symm⟩,k,?_,rfl,p⟩
      change Rows.label b.p = _
      rw [d]
      rfl
    · rw [d] at u; contradiction
  | @cont a b w t d _ ih =>
    rcases Cycle.classify r t (.inl d) with ⟨_,u,_⟩|⟨e,_,v⟩
    · rw [d] at u; contradiction
    · obtain ⟨js,k,p⟩ := turn t
      obtain ⟨j,ds,z,g,f,m,l,o⟩ := ih v
      exact ⟨j+1,js++ds,z,remaining e g,by rw [List.length_append];omega,m,l,
        ExactMemory.join p o⟩

theorem cost (q : Fin n) (M : ROM.Machine n) (h : LogProof.Result (M false) (Contract.input q z) w)
    (f : signal (atInput q M z) i) :
    let p := file q M
    ∃ (k : Nat) (js : List Nat) (a : Rows.State),
      First (M false) (Contract.input q z) k w ∧
      Journey (scan p z) js (.run a) ∧ a.pc = Rows.Pc.stop ∧ a.out = w ∧
      2*(k+1)+w.length ≤ js.length ∧ 79*js.length ≤ gain js ∧
      fixed p z + charge (reserve p z) js.length ≤ i := by
  obtain ⟨k,js,a,t,m,d,e,j⟩ := clock (Cycle.init q M [] z) ((Cycle.graph q M [] z w).mp h)
  have tail : Journey (scan (file q M) z) js (.run a) := j
  obtain ⟨p,v,_⟩ := Quadratic.invoice tail d f
  exact ⟨k,js,a,t,tail,d,e,m,v,p⟩

#print axioms Fixed50.SourceClock.unique
#print axioms Fixed50.SourceClock.remaining
#print axioms Fixed50.SourceClock.turn
#print axioms Fixed50.SourceClock.clock
#print axioms Fixed50.SourceClock.cost
end Fixed50.SourceClock
