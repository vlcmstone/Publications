import F50FrontRow

/- No assumed legality of the chosen edge in the dynamic relation.
   Recover that premise for every finite execution from a valid file,
   including every sequence of low and high choices. -/
namespace Fixed50.Legal
open Bare Relay Physical Boundaries
open Fixed50.Between (Zone)
open Fixed50.FrontRow (front)
open Fixed50.Future (Choice Ready Extends)
open Fixed50.Priority (firstOf)
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
variable {n : Nat} {p : Fin n} {M : ROM.Machine n}
  {s t : Config} {i : Line} {e : Action} {r w : List Tree}

inductive Route (s : Config) (r : List Tree) : Config → List Tree → Prop
  | here : Route s r s r
  | more {t : Config} {w : List Tree} {i : Line} {e : Action} : Route s r t w → front t = some i → e ∈ i.edges →
      Route s r (update i e t) (addition i.phase e ++ w)

structure Sound (p : Fin n) (M : ROM.Machine n) (s : Config) (r : List Tree) : Prop where
  region : Zone p M s
  safe : s.safe
  slots : Store s r
  answers : Correct s r

theorem initial (p : Fin n) (M : ROM.Machine n) (z : Word) :
    Sound p M (start (file p M) z) (data (channel (file p M) z)) := by
  obtain ⟨k,u⟩ := Fixed50.Initial.init Grid.initialQuestions _ (positive (file p M) z)
  exact ⟨Between.initial p M z,positive _ _,k,u⟩

theorem after (h : Sound p M s r) (d : front s = some i) (g : e ∈ i.edges) :
    Choice s i e ∧ Sound p M (update i e s) (addition i.phase e ++ r) := by
  have v := (FrontRow.choices h.region).mpr ⟨d,g⟩
  have q := (FrontRow.usable h.region d).2.2 _ g
  have u := Future.install h.slots v
  exact ⟨v,q.2,safeUpdate q.1,u.1,u.2⟩

theorem walk (h : Sound p M s r) (u : Route s r t w) :
    Sound p M t w ∧ Extends s r t w := by
  induction u with
  | here => exact ⟨h,.here⟩
  | more _ d g ih =>
    have v := after ih.1 d g
    exact ⟨v.2,.more ih.2 v.1⟩

theorem logic (h : Zone p M s) (g : Route s r t w) : Zone p M t ∧ Extends s r t w := by
  induction g with
  | here => exact ⟨h,.here⟩
  | more _ d v ih =>
    exact ⟨((FrontRow.usable ih.1 d).2.2 _ v).2,.more ih.2
      ((FrontRow.choices ih.1).mpr ⟨d,v⟩)⟩

theorem same (h : Zone p M s) :
    Route s r t w ↔ Extends s r t w := by
  refine ⟨fun u => (logic h u).2,?_⟩
  intro u
  induction u with
  | here => exact .here
  | more _ j ih => exact .more ih (FrontRow.fromChoice j) j.edge

/-- Quantifying over continuations that use no legality premise gives
    exactly the same memory contract throughout the program region. -/
theorem unchecked (h : Zone p M s) (r : List Tree) :
    Ready s r ↔ ∀ {t w}, Route s r t w → Future.Asked t w := by
  constructor
  · intro j t w a
    exact j ((same h).mp a)
  · intro j t w a
    exact j ((same h).mpr a)

theorem blocked (z : Zone p M s) : step s = none ↔ s.phase = Phase.run .stop := by
  have b : (front s).bind (fun i => select i s) = step s := Priority.bindFirst s rows
  rw [← b]
  constructor
  · intro h
    rcases FrontRow.alternative z with g|⟨i,u,v,k⟩
    · exact g.1
    cases a : i.edges with
    | nil => exact (v a).elim
    | cons e t =>
      have f := (k e (by rw [a];simp)).1
      rw [u,Option.bind_some,select,a] at h
      simp [f] at h
  · intro h
    rw [FrontRow.stop h]
    rfl

theorem enabledAt (h : Sound p M s r) (d : front s = some i) :
    ∃ a b, rows = a ++ i::b ∧ Future.Silent s a ∧ i.probe = 0 ∧ enabled i s = true ∧
      (∃ o, Machine.Eval (question i (address b)) [] r true o) ∧ i.edges ≠ [] ∧
      ∀ e ∈ i.edges, allowed e s = true ∧
        Machine.Eval (writer i.phase e) [] [] false (addition i.phase e) ∧
        Sound p M (update i e s) (addition i.phase e ++ r) := by
  obtain ⟨⟨a,b,c,x⟩,g⟩ := FrontRow.seen d
  have j : i.probe = 0 := by
    by_contra v
    rw [Trial.probeOff v] at g
    contradiction
  have m : i ∈ rows := by rw [c];simp
  have u := h.answers c j
  rw [g] at u
  refine ⟨a,b,c,x,j,g,u,(FrontRow.usable h.region d).2.1,?_⟩
  intro e t
  have v := after h d t
  exact ⟨v.1.legal,Future.writers i m e t,v.2⟩

theorem valid (p : Fin n) (M : ROM.Machine n) (z : Word) :
    let a := start (file p M) z
    let l := data (channel (file p M) z)
    (Route a l t w ↔ Extends a l t w) ∧
      (Route a l t w → Sound p M t w ∧ Ready t w ∧
        (step t = none ↔ t.phase = Phase.run .stop) ∧
        firstOf Priority.narrowed t rows = front t ∧
        ∀ i e, Choice t i e ↔ front t = some i ∧ e ∈ i.edges) := by
  have h := initial p M z
  refine ⟨same h.region,fun g => ?_⟩
  have k := (walk h g).1
  exact ⟨k,Future.ready k.slots (Future.ordinary k.answers),blocked k.region,
    Priority.priority _,fun _ _ => FrontRow.choices k.region⟩

#print axioms Fixed50.Legal.initial
#print axioms Fixed50.Legal.after
#print axioms Fixed50.Legal.walk
#print axioms Fixed50.Legal.logic
#print axioms Fixed50.Legal.same
#print axioms Fixed50.Legal.unchecked
#print axioms Fixed50.Legal.blocked
#print axioms Fixed50.Legal.enabledAt
#print axioms Fixed50.Legal.valid
end Fixed50.Legal
