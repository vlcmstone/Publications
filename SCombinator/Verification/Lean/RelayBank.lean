import RelayLocal
import RelayLedger

namespace Relay.Bank
open Bare Bare.Tree Engine Drive Stacks Input Rows Packets Compile
open Blocks (Version digit)
open Machine (Eval Large)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {v : Version} {u : State} {i : Row} {z : Tree} {l : List Tree}

def addition (v : Version) (i : Row) : List Tree :=
  match i.edges with
  | [] => []
  | j::_ => (pack true 0 (plan v i.pc j none)).2
inductive History (v : Version) : State → List Tree → Prop where
  | init (r w) : History v (Local.initial r w) (Compile.data v r w)
  | write {s : State} {l : List Tree} {i : Row} {j : Action} {js : List Action} : History v s l → i ∈ rows → enabled i s = true →
      i.edges = j::js → allowed j s = true →
      History v (update i j s) (addition v i ++ l)

def Memory (v : Version) (s : State) (z : Tree) :=
  ∃ l, History v s l ∧ Stack .right (Orientation.bottom (controller v)) l z

/-- Only list evaluation occurs here. The statement covers arbitrarily many
    committed versions, including both empty-bottom conventions. -/
def Reads (v : Version) : Prop :=
  ∀ {s l}, History v s l → ∀ {a : List Row} {i : Row} {t : List Row},
    rows = a ++ i::t → i.probe = 0 →
    ∃ r, Eval (question i (address t)) [] l (enabled i s) r
/-- Each writer exits on the left without even seeing the previous right stack. -/
def Writes (v : Version) : Prop :=
  ∀ i ∈ rows, Eval (Ledger.selected v i) [] [] false (addition v i)

def Wide (w : List Tree) := ∀ t ∈ w, t ≠ S
@[simp] theorem empty : Wide [] := by intro x e; cases e
@[simp] theorem both {a b} : Wide (a++b) ↔ Wide a ∧ Wide b := by
  constructor
  · intro h
    exact ⟨fun _ e => h _ (List.mem_append.mpr (.inl e)),
      fun _ e => h _ (List.mem_append.mpr (.inr e))⟩
  · rintro ⟨u,v⟩ t e
    exact (List.mem_append.mp e).elim (u t) (v t)
@[simp] theorem item {x w} : Wide (x::w) ↔ x ≠ S ∧ Wide w := by simp [Wide]
theorem rep {x : Tree} (h : x ≠ S) (n) : Wide (List.replicate n x) := by
  induction n with
  | zero => exact empty
  | succ n ih => rw [List.replicate_succ]; exact item.mpr ⟨h,ih⟩
@[simp] theorem Aok : A ≠ S := Engine.base.2
@[simp] theorem Bok : B ≠ S := by intro h; cases h
@[simp] theorem opA (w : List Tree) : op A w ≠ S := Well.makeNe A Aok w
@[simp] theorem opB (w : List Tree) : op B w ≠ S := Well.makeNe B Bok w
@[simp] theorem ra (n : Nat) : Wide (a n) := rep Aok n
@[simp] theorem rb (n : Nat) : Wide (b n) := rep Bok n
@[simp] theorem tiles (h s k : Nat) : Wide (tile h s k) := by simp [tile,rep Aok,rep Bok]
@[simp] theorem raw (v : Version) (b : Bool) : Wide (digit v b) := by
  cases v <;> cases b <;> simp [digit,letters,Blocks.compact]
@[simp] theorem digits (v : Version) (w : List Bool) : Wide (w.flatMap (digit v)) := by
  induction w <;> simp [*]
theorem asks (i : Row) (pos gap : Nat) : Wide (ask i pos gap).front := by simp [ask]
theorem tests (q : Pc) (pos gap : Nat) (w : List Row) :
    ∀ p ∈ (guards q pos gap w).1, Wide p.front := by
  induction w generalizing pos gap with
  | nil => intro p h; cases h
  | cons i w ih =>
    rw [guards]
    split
    · intro p h
      rcases List.mem_cons.mp h with rfl|u
      · exact asks _ _ _
      · exact ih _ _ p u
    · exact ih _ _
@[simp] theorem fresh (v : Version) (n : Nat) : Wide (initial v n) := by
  have g : ∀ p ∈ plan v .scan holds (some n), Wide p.front := by
    intro p h
    unfold plan at h
    rcases List.mem_append.mp h with k|k
    · exact tests _ _ _ _ p k
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp k
      simp [lane]
  intro x e
  obtain ⟨p,h,t⟩ := List.mem_flatMap.mp e
  exact (show Wide (rawPacket p) by simp [rawPacket,g p h]) x t
theorem large (v : Version) (r w : List Bool) : Large (Compile.data v r w) := by
  have k : Wide (Compile.data v r w) := by
    simp [Compile.data,front,internal,romEnd,Compile.rear]
  exact fun _ e => ⟨Fabric.bank v r w _ e,k _ e⟩

theorem init (v : Version) (r w : List Bool) :
    Memory v (Local.initial r w) (Start.bank v r w) := by
  have p := prog v rows
  obtain ⟨k,d⟩ := Fabric.loaded v r w
  have g : Big (Blocks.body v (store v r) w) := ⟨k,d⟩
  have m : Stack .right (Orientation.bottom (controller v)) (Compile.data v r w)
      (Blocks.body v (store v r) w) := by
    have e : Blocks.body v (store v r) w =
        load (Compile.data v r w) (Orientation.bottom (controller v)) :=
      (concat (front v r ++ w.flatMap (digit v)) Compile.rear (Orientation.bottom (controller v))).symm
    rw [e]
    exact Machine.load (Stacks.bottom p) (large v r w)
  have f : Big (Start.bank v r w) :=
    ⟨(Fabric.valid v r w).1,by simp [Start.bank,BinaryShell.firstArg]⟩
  exact ⟨_,.init r w,m.shift f ⟨fun _ h => ⟨_,move7 p g h⟩,fun _ h => ⟨_,move8 p g h⟩⟩⟩

theorem renew (m : Memory v u z) {x} (a : Big x) : Memory v u (bridge z x) := by
  obtain ⟨r,h,w⟩ := m
  have k := w.size
  exact ⟨r,h,w.shift (Stacks.bb k a)
    ⟨fun _ b => ⟨_,move38 k b a⟩,fun _ b => ⟨_,move39 k b a⟩⟩⟩

#print axioms Relay.Bank.large
#print axioms Relay.Bank.init
#print axioms Relay.Bank.renew
end Relay.Bank
