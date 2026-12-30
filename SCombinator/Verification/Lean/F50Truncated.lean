import F50Legal

/- As a predicate on arbitrary states, nonempty plus all five ports
   and all guard answers is not a transition-progress criterion. -/
namespace Fixed50.Truncated
open Bare Relay Physical Boundaries
open Fixed50.Between (Zone)
open Fixed50.FrontRow (front)
open Fixed50.Future (Choice Ready)
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
variable {s t : Config} {js : List Nat} {n : Nat}

def Separated : Config → Prop
  | .load _ w => ∃ p z, w = channel p z
  | .run _ => True

theorem pull {j : Nat} (h : step s = some (j,t)) (u : Separated t) : Separated s := by
  cases s with
  | run => exact True.intro
  | load y w =>
    cases w with
    | nil => change none=some (j,t) at h; cases h
    | cons b w =>
      cases b with
      | false => exact ⟨[],w,rfl⟩
      | true =>
        cases w with
        | nil => change none=some (j,t) at h; cases h
        | cons b w =>
          cases w with
          | nil => cases b <;> change none=some (j,t) at h <;> cases h
          | cons d w =>
            have g : step (.load y (true::b::d::w)) =
                some (takeId b,.load (b::y) (d::w)) := by cases b <;> rfl
            have e := (Prod.mk.inj (Option.some.inj (h.symm.trans g))).2
            rw [e] at u
            obtain ⟨p,z,a⟩ := u
            exact ⟨b::p,z,by rw [a];rfl⟩

theorem quiet (h : Quiet s js t) (u : Separated t) : Separated s := by
  induction h with
  | nil => exact u
  | cons _ _ _ _ d _ ih => exact pull d (ih u)

theorem framing (y w : Word) :
    (∃ p z, w = channel p z) ↔ ∃ js u, Quiet (.load y w) js (.run u) := by
  constructor
  · rintro ⟨p,z,rfl⟩
    exact ⟨_,_,readProgram p y z⟩
  · rintro ⟨js,u,h⟩
    exact quiet h True.intro

theorem zone {p : Fin n} {M : ROM.Machine n} (g : Zone p M s) : Separated s := by
  induction g with
  | endAt | forkAt => exact True.intro
  | next h _ _ ih => exact pull h ih

def bad := Config.load [] [true]
def memory := data [true]
def line := Line.take false

theorem minimal (w : Word) (h : w ≠ []) (l : w.length ≤ 1) :
    step (.load [] w) = none ↔ w = [true] := by
  cases w with
  | nil => contradiction
  | cons b w =>
    have u : w=[] := List.eq_nil_of_length_eq_zero (by simpa using l)
    subst w
    cases b
    · change some (64,Config.run (restore [] [] [])) = none ↔ [false] = [true]
      simp
    · exact ⟨fun _ => rfl,fun _ => rfl⟩

theorem excluded : ¬Separated bad ∧ (∀ p : Fin n, ∀ M : ROM.Machine n, ¬Zone p M bad) := by
  have g : ¬Separated bad := by
    rintro ⟨p,z,u⟩
    cases p with
    | nil =>
      change [true] = false::z at u
      cases u
    | cons b p =>
      change [true] = true::b::channel p z at u
      have a := (List.cons.inj u).2
      contradiction
  exact ⟨g,fun _ _ h => g (zone h)⟩

theorem blocked : front bad = some line ∧ step bad = none ∧ bad.phase ≠ Phase.run .stop ∧
    ∀ i e, ¬ Choice bad i e := by
  refine ⟨rfl,rfl,by decide,?_⟩
  intro i e h
  have g : i=line := Option.some.inj ((FrontRow.fromChoice h).symm.trans rfl)
  subst i
  have k : e=Action.take false := List.mem_singleton.mp h.edge
  have a := h.legal
  subst e
  change false=true at a
  cases a

theorem isolated {s r} (h : Future.Extends bad memory s r) : s = bad := by
  induction h with
  | here => rfl
  | more _ g ih =>
    rw [ih] at g
    exact (blocked.2.2.2 _ _ g).elim

theorem separation :
    let r := addition Phase.load (.take false) ++ memory
    Legal.Route bad memory (.load [false] []) r ∧
      ¬Future.Extends bad memory (.load [false] []) r := by
  have go := Legal.Route.more (s:=bad) (r:=memory) (t:=bad) (w:=memory)
    (i:=line) (e:=.take false) .here blocked.1 (by exact List.mem_cons_self)
  have z : update line (.take false) bad = .load [false] [] := rfl
  have p : line.phase=Phase.load := rfl
  rw [z,p] at go
  refine ⟨go,?_⟩
  intro h
  have g : Config.load [false] [] = Config.load [] [true] := isolated h
  have u := (Config.load.inj g).1
  contradiction

theorem counterexample :
    bad.safe ∧ History bad memory ∧ Store bad memory ∧ Correct bad memory ∧
    Ready bad memory ∧ front bad = some line ∧
    (∃ v, Machine.Eval (question line 2) [] memory true v) ∧
    (∀ e ∈ line.edges, allowed e bad = false) ∧ step bad = none ∧
    (∀ js u, ¬ Quiet bad js (.run u)) := by
  have h : History bad memory := .init [true] (by decide)
  have a := Fixed50.Initial.init Grid.initialQuestions [true] (by decide)
  have d : rows = rows.take 2 ++ line :: rows.drop 3 := by rfl'
  have r : Correct bad memory := a.2
  have u := r d rfl
  rw [show address (rows.drop 3)=2 by rfl', show enabled line bad=true by rfl] at u
  have ready : Ready bad memory := by
    intro t l path
    cases path with
    | here => exact Future.ordinary r
    | more d c =>
      rw [isolated d] at c
      exact (blocked.2.2.2 _ _ c).elim
  refine ⟨by exact List.cons_ne_nil _ _,h,a.1,r,ready,blocked.1,u,?_,rfl,?_⟩
  · intro e k
    have m : e = Action.take false := List.mem_singleton.mp k
    subst e
    rfl
  · exact fun _ _ g => (excluded (n:=0)).1 (quiet g True.intro)

#print axioms Fixed50.Truncated.pull
#print axioms Fixed50.Truncated.quiet
#print axioms Fixed50.Truncated.framing
#print axioms Fixed50.Truncated.zone
#print axioms Fixed50.Truncated.minimal
#print axioms Fixed50.Truncated.excluded
#print axioms Fixed50.Truncated.blocked
#print axioms Fixed50.Truncated.isolated
#print axioms Fixed50.Truncated.separation
#print axioms Fixed50.Truncated.counterexample
end Fixed50.Truncated
