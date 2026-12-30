import F50ProbeExit
import F50Checked
import RelayDetach

/- What can be determined from the *list* at a memory boundary?
   One-sided preservation of Boolean answers already determines the
   control phase and all five words. The journal has a separate role. -/
namespace Fixed50.Snapshot
open Bare Relay Physical Boundaries
open Input (B G)
open Drive (Big)
open Machine (Large)
open Fixed50.Responses (Refines Reports probe tailAt)
open Fixed50.ProbeExit (Compatible)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

variable {l : List Tree} {u w : Word} {s t : Config} {x y r z : List Tree} {i : Line} {p : Phase}

theorem correct (h : History s x) : Store s x ∧ Correct s x :=
  history (Fixed50.Initial.init Fixed50.Grid.initialQuestions) Fixed50.Grid.laws.2.2 h

theorem noProbe (h : History s x) : s.phase ≠ .run .probe := by
  cases h with
  | init => intro e; cases e
  | @write a l k e g u b v d =>
    have f : rows.all (fun m => m.edges.all (fun j => decide (j.dest ≠ .run .probe))) = true := by
      decide
    rw [(updated (correct g).1 b v d).1]
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp f k u) e v)

def marker (p : Phase) (i : Line) :=
  decide (i.phase = p ∧ i.rank = 0 ∧ i.probe = 0)

/-- Only the probe and stop phases lack an unconditional row. -/
theorem covers (a : p ≠ .run .probe) (b : p ≠ .run .stop) :
    rows.any (marker p) = true := by
  cases p with
  | load => rfl'
  | run pc =>
    cases pc <;> first | exact False.elim (a rfl) | exact False.elim (b rfl) | rfl'

theorem ready (q : i.phase = s.phase) (u : i.rank = 0) (v : i.probe = 0) :
    enabled i s = true := by
  cases i with
  | old k =>
    cases s with
    | load => cases q
    | run a =>
      have q' : k.pc = a.pc := Phase.run.inj q
      have u' : k.rank = 0 := u
      have v' : k.probe = 0 := v
      simp [enabled,Rows.enabled,Rows.test,q',u',v']
  | separate => cases u
  | take c =>
    cases c with
    | false => cases u
    | true => cases s <;> first | rfl | cases q

theorem splitAtRow {l : List Line} (u : i ∈ l) : ∃ a b, l = a ++ i::b := by
  induction l with
  | nil => cases u
  | cons k l ih =>
    rcases List.mem_cons.mp u with e|h
    · subst k; exact ⟨[],l,rfl⟩
    · obtain ⟨a,b,t⟩ := ih h
      exact ⟨k::a,b,by rw [t];rfl⟩

def Fits (x : List Tree) (s : Config) : Prop :=
  s.phase ≠ .run .probe ∧ Correct s x ∧
  ∀ j, j < 5 → Reports x (addressOf s.phase j) (s.slot j)

theorem fits (h : History s x) : Fits x s :=
  ⟨noProbe h,(correct h).2,fun j g => Responses.read ((correct h).1 j g)⟩

theorem forward (h : Refines x y) (g : Fits x s) : Fits y s := by
  refine ⟨g.1,?_,fun j k => Responses.transfer h (g.2.2 j k)⟩
  intro a i l q v
  exact h (k:=question i (address l)) (l:=[]) (b:=enabled i s) (g.2.1 q v)

theorem empty : Large [] := by intro k h; cases h
theorem cons {k : Tree} (v : Big k) (p : Large l) : Large (k::l) := by
  intro j h
  rcases List.mem_cons.mp h with e|g
  · subst j; exact v
  · exact p j g
theorem cat (f : Large l) (g : Large r) : Large (l++r) := by
  intro j h
  exact (List.mem_append.mp h).elim (f j) (g j)
theorem bigB : Big B := ⟨Well.bb,Bank.Bok⟩
theorem bigG : Big G := ⟨Well.gg,by intro h; cases h⟩
theorem skip (n : Nat) : Large (Packets.b n) := by
  induction n with
  | zero => exact empty
  | succ n ih =>
    rw [Packets.b,List.replicate_succ]
    exact cons bigB ih
theorem addressLarge (p : Phase) (j : Nat) : Large (addressOf p j) :=
  cat (skip (rows.length + Physical.off p j)) (cons bigG empty)
theorem asked (h : Large l) (n : Nat) : Large (l ++ probe n) :=
  cat h (cat (skip (1+Packets.rankOffset n)) (cons bigG (cons bigB (cons bigB empty))))
theorem tail (h : Large l) : Large (tailAt l) := by
  have f : Big (Packets.emitter .balanced .pop) :=
    ⟨Fabric.emitOK .balanced .pop,Bank.opA [Input.A]⟩
  exact cat h (cat (skip 6) (cons f empty))

theorem words (e : Compatible x y) (g : Large l)
    (h : Reports x l u) (k : Reports y l w) : u = w := by
  refine Responses.compareWords (D:=Large) tail ?_ g h k
  intro a n b c m u v
  exact e (asked m n) u v

theorem row (e : Compatible x y) (a : Correct s x) (b : Correct t y)
    (g : i ∈ rows) (q : i.probe = 0) : enabled i s = enabled i t := by
  obtain ⟨c,l,f⟩ := splitAtRow g
  exact e (k:=question i (address l)) (b:=enabled i s) (c:=enabled i t)
    empty (a f q) (b f q)

theorem live (e : Compatible x y) (a : Fits x s) (b : Fits y t)
    (k : s.phase ≠ .run .stop) : s.phase = t.phase := by
  obtain ⟨i,u,v⟩ := List.any_eq_true.mp (covers a.1 k)
  obtain ⟨q,g,d⟩ := of_decide_eq_true v
  exact q.symm.trans (phaseOf ((row e a.2.1 b.2.1 u d).symm.trans (ready q g d)))

def Same (s t : Config) : Prop :=
  s.phase = t.phase ∧ ∀ j, j < 5 → s.slot j = t.slot j

theorem same (e : Compatible x y) (a : Fits x s) (b : Fits y t) : Same s t := by
  have f : s.phase = t.phase := by
    by_cases h : s.phase = .run .stop
    · by_cases g : t.phase = .run .stop
      · exact h.trans g.symm
      · exact (live (ProbeExit.symm e) b a g).symm
    · exact live e a b h
  refine ⟨f,?_⟩
  intro j h
  have p := a.2.2 j h
  rw [f] at p
  exact words e (addressLarge _ _) p (b.2.2 j h)

theorem recover (a : History s x) (b : History t y) (h : Refines x y) : Same s t :=
  same (x:=y) (y:=y) (fun _ f g => Responses.agree f g) (forward h (fits a)) (fits b)

theorem extensional (e : Same s t) (f : s.out = t.out) : s = t := by
  obtain ⟨q,h⟩ := e
  have y := h 0 (by decide)
  have r := h 1 (by decide)
  have l := h 2 (by decide)
  have u := h 3 (by decide)
  have x := h 4 (by decide)
  cases s with
  | load a b =>
    cases t with
    | run => cases q
    | load c d =>
      change a = c at y
      change b = d at r
      subst c; subst d; rfl
  | run a =>
    cases t with
    | load => cases q
    | run b =>
      cases a; cases b
      simp only [Config.phase,Phase.run.injEq,Config.out,Config.slot,Rows.slot] at q f y r l u x
      subst_vars
      rfl

/-- Notes may be compared after separate free reductions to a common list. -/
theorem snapshot (a : History s x) (b : History t y) (h : Refines x y)
    (m : Beacon.Notes r s.out) (n : Beacon.Notes z t.out) {w : List Tree}
    (j : Free.Rel r w) (k : Free.Rel z w) : s = t :=
  extensional (recover a b h) ((Lock.stable m.1 j).symm.trans (Lock.stable n.1 k))

theorem inventoryCounts :
    rows.length = 50 ∧ (rows.flatMap Line.edges).length = 47 ∧
    ((rows.flatMap Line.edges).length+1)*5 = 240 ∧
    ((rows.flatMap Line.edges).length+1)*(rows.filter (fun i => i.probe == 0)).length = 2208 := by
  rw [inventory.1,inventory.2.2.2.1,inventory.2.2.2.2.2.1]
  decide

#print axioms Fixed50.Snapshot.correct
#print axioms Fixed50.Snapshot.noProbe
#print axioms Fixed50.Snapshot.covers
#print axioms Fixed50.Snapshot.ready
#print axioms Fixed50.Snapshot.fits
#print axioms Fixed50.Snapshot.forward
#print axioms Fixed50.Snapshot.addressLarge
#print axioms Fixed50.Snapshot.asked
#print axioms Fixed50.Snapshot.tail
#print axioms Fixed50.Snapshot.words
#print axioms Fixed50.Snapshot.row
#print axioms Fixed50.Snapshot.live
#print axioms Fixed50.Snapshot.same
#print axioms Fixed50.Snapshot.recover
#print axioms Fixed50.Snapshot.extensional
#print axioms Fixed50.Snapshot.snapshot
#print axioms Fixed50.Snapshot.inventoryCounts
end Fixed50.Snapshot
