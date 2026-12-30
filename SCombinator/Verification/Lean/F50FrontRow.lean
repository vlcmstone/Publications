import F50Between
import F50Priority
import F50Future
import F50Simulation

/- Selecting the first enabled line and showing that *every* offered
   edge is legal are separate obligations. They hold at true forks,
   even on the arm that deterministic step does not use. -/
namespace Fixed50.FrontRow
open Bare Relay
open Fixed50.Between (Zone port)
open Fixed50.Priority (firstOf)
open Fixed50.Future (Silent Choice)
set_option maxHeartbeats 2050000
set_option maxRecDepth 8192
variable {n : Nat} {p : Fin n} {M : ROM.Machine n}
  {s t : Config} {i : Line} {a b : List Line} {j : Nat} {e : Action}

def front (s : Config) := firstOf enabled s rows

theorem reach (d : rows = a ++ i::b) (u : Silent s a) (h : enabled i s = true) :
    front s = some i := by
  rw [front,d]
  clear d
  induction a with
  | nil => simp [firstOf,h]
  | cons k a ih =>
    rw [List.cons_append,firstOf,u k List.mem_cons_self]
    exact ih (fun y g => u y (List.mem_cons_of_mem _ g))

theorem seen (h : firstOf enabled s a = some i) :
    (∃ l r, a=l++i::r ∧ Silent s l) ∧ enabled i s = true := by
  induction a with
  | nil => contradiction
  | cons k a ih =>
    rw [firstOf] at h
    cases v : enabled k s with
    | true =>
      rw [v,ite_eq_left rfl] at h
      have z := Option.some.inj h
      subst k
      exact ⟨⟨[],a,rfl,by simp [Silent]⟩,v⟩
    | false =>
      rw [v,ite_eq_right (by decide : false ≠ true)] at h
      obtain ⟨⟨l,r,g,f⟩,w⟩ := ih h
      refine ⟨⟨k::l,r,by rw [g,List.cons_append],?_⟩,w⟩
      intro y u
      exact (List.mem_cons.mp u).elim (fun e => e.symm ▸ v) (f y)

theorem fromChoice (h : Choice s i e) : front s = some i := by
  obtain ⟨l,r,d,m⟩ := h.reached
  exact reach d m h.guard

theorem stop (h : s.phase = Phase.run .stop) : front s = none := by
  cases s with
  | load => contradiction
  | run a =>
    cases v : front (.run a) with
    | none => rfl
    | some i =>
      obtain ⟨⟨l,r,d,_⟩,u⟩ := seen v
      have k : i ∈ rows := by rw [d];simp
      have e : a.pc = Rows.Pc.stop := Phase.run.inj h
      rw [Simulation.disabled e i k] at u
      contradiction

theorem one (h : step s = some (j,t)) (ne : j ≠ 8) :
    ∃ i w, front s = some i ∧ i.edges = [w] ∧ allowed w s = true ∧ update i w s=t := by
  obtain ⟨l,i,r,w,es,d,u,g,v,a,rfl,rfl⟩ := Fixed50.first h
  have b : i ∈ rows := by rw [d];simp
  have z := (List.all_eq_true.mp inventory.2.2.2.2.2.2 i b)
  have f := of_decide_eq_true (Bool.and_eq_true_iff.mp z).2
  have o : i.probe = 0 := by
    by_contra x
    rw [Trial.probeOff x] at g
    contradiction
  rw [o,ite_eq_left rfl,ite_eq_right ne,v,List.length_cons] at f
  have k : es = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst es
  exact ⟨i,w,reach d u g,v,a,rfl⟩

def Open (p : Fin n) (M : ROM.Machine n) (s : Config) (i : Line) :=
  front s = some i ∧ i.edges ≠ [] ∧
  ∀ e ∈ i.edges, allowed e s = true ∧ Zone p M (update i e s)

theorem pair (p q : Fin n) (M : ROM.Machine n) (r l : Word) :
    Open p M (.run (port p M q r l)) (.old Bifurcate.fork) := by
  refine ⟨by rfl',List.cons_ne_nil _ _,?_⟩
  intro e h
  change e ∈ [Action.old (Bifurcate.choice false),Action.old (Bifurcate.choice true)] at h
  rcases List.mem_cons.mp h with rfl|u
  · exact ⟨rfl,Between.arms p q M r l false⟩
  · have z := List.mem_singleton.mp u
    subst e
    exact ⟨rfl,Between.arms p q M r l true⟩

theorem alternative (g : Zone p M s) :
    (s.phase = Phase.run .stop ∧ front s = none) ∨ ∃ i, Open p M s i := by
  cases g with
  | @endAt a h =>
    have e : (Config.run a).phase = Phase.run .stop := congrArg Phase.run h
    exact Or.inl ⟨e,stop (s:=.run a) e⟩
  | forkAt q r l => exact Or.inr ⟨_,pair p q M r l⟩
  | next u d v =>
    obtain ⟨i,w,a,b,c,k⟩ := one u d
    refine Or.inr ⟨i,a,by rw [b];simp,?_⟩
    intro z h
    rw [b,List.mem_singleton] at h
    subst z
    exact ⟨c,k.symm ▸ v⟩

theorem usable (g : Zone p M s) (h : front s = some i) : Open p M s i := by
  rcases alternative g with ⟨_,d⟩|⟨j,f⟩
  · rw [h] at d
    contradiction
  · have k := Option.some.inj (f.1.symm.trans h)
    subst j
    exact f

theorem choices (g : Zone p M s) :
    Choice s i e ↔ front s = some i ∧ e ∈ i.edges := by
  refine ⟨fun h => ⟨fromChoice h,h.edge⟩,?_⟩
  rintro ⟨a,b⟩
  have z := seen a
  exact ⟨z.1,z.2,b,((usable g a).2.2 e b).1⟩

#print axioms Fixed50.FrontRow.reach
#print axioms Fixed50.FrontRow.seen
#print axioms Fixed50.FrontRow.fromChoice
#print axioms Fixed50.FrontRow.stop
#print axioms Fixed50.FrontRow.one
#print axioms Fixed50.FrontRow.pair
#print axioms Fixed50.FrontRow.alternative
#print axioms Fixed50.FrontRow.usable
#print axioms Fixed50.FrontRow.choices
end Fixed50.FrontRow
