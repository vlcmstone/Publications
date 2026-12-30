import F50Bank
import RelayGrid

namespace Fixed50.Boundaries
open Bare Bare.Tree Relay Physical
open Input (A B G)
open Machine (Eval)
open Segment (Seg)
open Packets (a b)
open Access (Port)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def testAt : Line → List Tree
  | .old i => Access.testAt i
  | .separate => b 3 ++ [G,B,B]
  | .take false => Ports.askSecond
  | .take true => b 1 ++ [G,B,B]
def changeAt : Edit → List Tree
  | .old e => Access.changes .balanced e
  | .two => Ports.twice .balanced
def addressOf (p : Phase) (j : Nat) := b (rows.length + off p j) ++ [G]
def next (p : Phase) (e : Action) (j : Nat) := addressOf p j ++ changeAt (e.edit j)
def PortsAt (s : Config) (x : List Tree) (ask : Nat → List Tree) :=
  ∀ j, j < 5 → Port .balanced x (ask j) j (s.slot j)
def Questions (p : Phase) (w : List Tree) (ask : Nat → List Tree) :=
  ∀ {a : List Line} {i : Line} {l : List Line}, rows = a ++ i::l → i.probe = 0 →
    let f := question i (address l)
    if i.phase = p then Seg f [] w A (ask i.lane ++ testAt i) []
    else ∃ r, Eval f [] w false r
def Correct (s : Config) (x : List Tree) :=
  ∀ {a : List Line} {i : Line} {l : List Line}, rows = a ++ i::l → i.probe = 0 →
    ∃ r, Eval (question i (address l)) [] x (enabled i s) r
def Layer (p : Phase) (e : Action) :=
  (∀ j, j < 5 → Seg A (addressOf e.dest j) (addition p e) A (next p e j) []) ∧
  Questions e.dest (addition p e) (next p e)
def Finite := ∀ i ∈ rows, ∀ e ∈ i.edges, Layer i.phase e
def Writes := ∀ i ∈ rows, ∀ e ∈ i.edges, Eval (writer i.phase e) [] [] false (addition i.phase e)

inductive History : Config → List Tree → Prop where
  | init (w : Word) : w ≠ [] → History (.load [] w) (data w)
  | write {s l i e} : History s l → i ∈ rows → enabled i s = true →
      e ∈ i.edges → allowed e s = true →
      History (update i e s) (addition i.phase e ++ l)

def Store (s : Config) (x : List Tree) := PortsAt s x (addressOf s.phase)
def Reads := ∀ {s x}, History s x → Correct s x
def Initial := ∀ w : Word, w ≠ [] → Store (.load [] w) (data w) ∧ Correct (.load [] w) (data w)
variable {s : Config} {i : Line} {e : Action} {x w : List Tree} {ask : Nat → List Tree}

theorem laneBound (u : i ∈ rows) : i.lane < 5 := by
  have g : rows.all (fun r => decide (r.lane < 5)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp g i u)

theorem phaseOf (h : enabled i s = true) : i.phase = s.phase := by
  cases i with
  | old k =>
    cases s with
    | load => contradiction
    | run z => exact congrArg Phase.run (Rows.guard h).1
  | separate => cases s <;> first | rfl | contradiction
  | take c => cases c <;> cases s <;> first | rfl | contradiction

theorem readAt (k : PortsAt s x ask) (v : s.safe) (u : i ∈ rows)
    (q : i.probe = 0) (f : i.phase = s.phase) :
    Eval A (ask i.lane ++ testAt i) x (enabled i s) [] := by
  have t := k i.lane (laneBound u)
  cases i with
  | old z =>
    cases s with
    | load => contradiction
    | run y =>
      have h : z.pc = y.pc := Phase.run.inj f
      have g : z.probe = 0 := q
      rw [show enabled (.old z) (.run y) = Rows.test z.lane (Rows.slot y z.lane) z.rank by
        simp [enabled,Rows.enabled,h,g]]
      exact Access.check (i:=z) t
  | separate =>
    cases s with
    | run => contradiction
    | load y r => exact Access.check (i:=⟨64,.probe,1,[],1,none,0⟩) t
  | take c =>
    cases s with
    | run => contradiction
    | load y r =>
      cases c with
      | true => exact Access.check (i:=⟨67,.probe,1,[],0,none,0⟩) t
      | false =>
        cases r with
        | nil => exact (v rfl).elim
        | cons z r => exact Ports.readSecond (u:=z) (w:=r) t

theorem verify (h : Questions s.phase w ask) (g : PortsAt s x ask) (v : s.safe) :
    Correct s (w++x) := by
  intro a i l d q
  have law := h d q
  dsimp only at law
  by_cases f : i.phase = s.phase
  · rw [ite_eq_left f] at law
    have mem : i ∈ rows := by rw [d]; simp
    have read := readAt g v mem q f
    exact ⟨[],law [] x (by simpa using read)⟩
  · rw [ite_eq_right f] at law
    obtain ⟨r,k⟩ := law
    have no : enabled i s = false := by
      cases z : enabled i s with
      | true => exact (f (phaseOf z)).elim
      | false => rfl
    rw [no]
    exact ⟨r++x,Machine.frame k x⟩

theorem updated (g : Store s x) (h : enabled i s = true)
    (u : e ∈ i.edges) (d : allowed e s = true) :
    (update i e s).phase = e.dest ∧ PortsAt (update i e s) x (next i.phase e) := by
  cases i with
  | old k =>
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp u
    cases s with
    | load => contradiction
    | run y =>
      have l : Rows.allowed j y = true := d
      have r : k.pc = y.pc := (Rows.guard h).1
      refine ⟨rfl,?_⟩
      intro a z
      change Port .balanced x (addressOf (.run k.pc) a ++ Access.changes .balanced (Rows.edit j a))
        a (Rows.slot (Rows.update k j y) a)
      rw [Access.newSlot,r]
      exact Access.port (g a z) _ (Access.legalSlot l a)
  | separate =>
    have f : e = .separate := List.mem_singleton.mp u
    subst e
    cases s with
    | run => contradiction
    | load y r =>
      refine ⟨rfl,?_⟩
      intro j z
      match j with
      | 1 => exact Access.port (g 1 z) .pop d
      | 0 | 2 | 3 | 4 => exact Access.port (g _ z) .keep rfl
      | a+5 => omega
  | take c =>
    have f : e = .take c := List.mem_singleton.mp u
    subst e
    cases s with
    | run => contradiction
    | load y r =>
      refine ⟨rfl,?_⟩
      intro j z
      match j with
      | 0 =>
        cases c
        · exact Access.port (g 0 z) .low rfl
        · exact Access.port (g 0 z) .high rfl
      | 1 =>
        match r with
        | [] | [_] | [_,_] => contradiction
        | a::b::t::w => exact Ports.portTwo (u:=a) (t:=b) (w:=t::w) (g 1 z)
      | 2 | 3 | 4 => exact Access.port (g _ z) .keep rfl
      | a+5 => omega

theorem history (a : Initial) (f : Finite) (k : History s x) :
    Store s x ∧ Correct s x := by
  induction k with
  | init w h => exact a w h
  | @write s l i e _ u h r d ih =>
    obtain ⟨p,g⟩ := updated ih.1 h r d
    have law := f i u e r
    constructor
    · unfold Store
      rw [p]
      exact fun j z => Access.forward (g j z) (law.1 j z)
    · have hq : Questions (update i e s).phase (addition i.phase e) (next i.phase e) := by
        rw [p]
        exact law.2
      intro left row right split zero
      exact verify hq g (safeUpdate d) split zero
theorem reads (a : Initial) (f : Finite) : Reads := fun h => (history a f h).2

#print axioms Fixed50.Boundaries.laneBound
#print axioms Fixed50.Boundaries.phaseOf
#print axioms Fixed50.Boundaries.readAt
#print axioms Fixed50.Boundaries.verify
#print axioms Fixed50.Boundaries.updated
#print axioms Fixed50.Boundaries.history
#print axioms Fixed50.Boundaries.reads
end Fixed50.Boundaries
