import F50Simulation
import RelaySchedule

/- The physical bank is fixed here, including both branches of the twin
   writer, the three new load rows and the exact positions of all probes. -/
namespace Fixed50.Temporal
open Bare Bare.Tree Relay Physical Boundaries Engine Envelope Transit Reach Pace
open Relay.Ledger (response)
open Trial (selected issued)
open Relay.Ordinary (saved returned one two naked dispatch)
open Relay.Compile (marks)
open Relay.Language (count)
open Relay.Taps (charge tail)
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

variable {u : Config} {i : Line} {z : Tree} {r : List Tree} {a rest : List Line}
def Mem (u : Config) (z : Tree) :=
  ∃ l, History u l ∧ Stack .right (Orientation.bottom controller) l z
def body (l : List Line) (z : Tree) := program l ⊛ t z
theorem init (p w : Word) :
    Mem (start p w) (Safety.firstArg (channel p w)) :=
  ⟨_,.init (channel p w) (positive p w),(loaded (data (channel p w)) (Orientation.bottom controller)).shift ⟨p7_3_3 _ _,p8_4_4 _ _⟩⟩
theorem renew (m : Mem u z) (x : Tree) : Mem u (bridge z x) := by
  obtain ⟨r,h,w⟩ := m
  exact ⟨r,h,w.shift ⟨fun b => p38_3_3 z b x,fun b => p39_4_4 z b x⟩⟩

theorem ordinary {s : Config} (ok : enabled i s = true) : i.probe = 0 := by
  apply Classical.byContradiction
  intro g
  have v := Trial.probeOff (u:=s) g
  rw [ok] at v
  contradiction

def marksOK (i : Line) : Bool :=
  if i.tag ∈ marks then i.note.isNone
  else decide (i.edges.length≤1)
theorem marked : rows.all marksOK = true := by decide

theorem stampPath (i : Line) (m : i ∈ rows) (x : Tree) :
    Path 6 9 (stamp i (pen i) ⊛ x) (selected i ⊛ x) := by
  have g := List.all_eq_true.mp marked i m
  by_cases k : i.tag ∈ marks
  · simp only [marksOK,k,ite_true] at g
    have u : i.note = none := by
      cases h : i.note with
      | none => rfl
      | some x => rw [h] at g; contradiction
    simp only [stamp,pen,selected,k,ite_true,u]
    cases i.edges with
    | nil => exact one _ _ _
    | cons j r =>
      cases r with
      | nil => exact one _ _ _
      | cons f t => exact two _ _ _ _
  · simp only [marksOK,k,ite_false,decide_eq_true_eq] at g
    have u : pen i = selected i := by
      unfold pen selected
      cases h : i.edges with
      | nil => rfl
      | cons a r =>
        cases r with
        | nil => rfl
        | cons b r => simp [h] at g
    rw [u]
    cases e : i.note <;> simp only [stamp,k,ite_false,e]
    · exact naked _
    · exact one _ _ _

theorem trial (query : Reads) (edit : Writes) (d : rows = a ++ i::rest)
    (hist : History u r) (old : Stack .right (Orientation.bottom controller) r z)
    (ord : i.probe = 0) :
    ∃ x y, Stack .right (Orientation.bottom controller) (issued i ++ r) y ∧
      Path 7 2 (body (i::rest) z)
        (ret (Y (program rest) z) (response controller x (enabled i u)) ⊛ t y) := by
  let h := stamp i (pen i)
  let q := program rest
  let k := K h (Y q z)
  have m : i ∈ rows := by rw [d]; simp
  obtain ⟨_,c⟩ := query hist d ord
  obtain ⟨x,_,read⟩ := physical c (.nil (.refl _ k)) (old.shift (saved h q z))
  have start := (p31_7_8 z q h (question i (address rest))).trans read.1
  have mid := (start.trans (dispatch h (Y q z) x controller (enabled i u))).trans
    (stampPath i m _)
  have w := Machine.frame (Trial.writes edit m) r
  let carr := ret (Y q z) (response controller x (enabled i u))
  obtain ⟨y,f,write⟩ := physical w (.nil (.refl _ carr))
    (old.shift (returned q z controller x (enabled i u)))
  exact ⟨x,y,f rfl,mid.trans write.2⟩

theorem miss (query : Reads) (edit : Writes) (d : rows = a ++ i::rest)
    (mem : Mem u z) (ord : i.probe = 0) (f : enabled i u = false) :
    ∃ z', Mem u z' ∧ Path 7 7 (body (i::rest) z) (body rest z') := by
  obtain ⟨r,h,g⟩ := mem
  obtain ⟨x,y,_,path⟩ := trial query edit d h g ord
  rw [f] at path
  exact ⟨_,renew ⟨r,h,g⟩ y,(path.trans (p25_2_2 x _ y)).trans (p35_2_7 z y _)⟩

theorem hit (query : Reads) (edit : Writes) (d : rows = a ++ i::rest)
    (mem : Mem u z) (f : enabled i u = true)
    {e es} (edge : i.edges = e::es) (ok : allowed e u = true) :
    ∃ z', Mem (update i e u) z' ∧ Path 7 7 (body (i::rest) z) (body rows z') := by
  obtain ⟨r,h,g⟩ := mem
  obtain ⟨x,y,s,path⟩ := trial query edit d h g (ordinary f)
  rw [f] at path
  have m : i ∈ rows := by rw [d]; simp
  rw [issued,edge] at s
  exact ⟨y,⟨_,.write h m f (by rw [edge]; simp) ok,s⟩,path.trans (p28_2_7 x _ y _)⟩

def valid (i : Line) : Bool :=
  if i.probe = 0 then true else decide (i.probe = 2 ∨ i.probe = 3) &&
    i.edges.isEmpty && i.note.isNone && decide (i.tag ∉ marks)
theorem checked : rows.all valid = true := by decide
theorem probeRow {c : Nat} (m : i ∈ rows) (a : i.probe ≠ 0) (h : c < 3)
    (mem : Mem u z) :
    ∃ z', Mem u z' ∧ Span 7 7 (body (i::rest) z) (body rest z')
      c (count c i.probe) (bill c i.probe) 1 := by
  have e := List.all_eq_true.mp checked i m
  simp only [valid,a,ite_false,Bool.and_eq_true_iff,decide_eq_true_eq] at e
  obtain ⟨⟨⟨b,j⟩,f⟩,g⟩ := e
  have d : i.edges = [] := by
    cases k : i.edges with
    | nil => rfl
    | cons => rw [k] at j; contradiction
  have w : i.note = none := by
    cases k : i.note with
    | none => rfl
    | some => rw [k] at f; contradiction
  have eq : stamp i (pen i) = Input.A := by simp [stamp,pen,d,w,g]
  let q := program rest
  refine ⟨_,renew mem (tail z q i.probe),?_⟩
  rw [body,program,question,ite_eq_right a,eq]
  exact Span.before (Transit.p31_7_8 z q Input.A _) (by omega) (charge z q b h)

#print axioms Fixed50.Temporal.init
#print axioms Fixed50.Temporal.renew
#print axioms Fixed50.Temporal.marked
#print axioms Fixed50.Temporal.stampPath
#print axioms Fixed50.Temporal.trial
#print axioms Fixed50.Temporal.miss
#print axioms Fixed50.Temporal.hit
#print axioms Fixed50.Temporal.checked
#print axioms Fixed50.Temporal.probeRow
end Fixed50.Temporal
