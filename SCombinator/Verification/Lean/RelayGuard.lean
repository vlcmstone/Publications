import RelaySanity
import RelayProjection

/- Check the long-key guard throughout the actual compiler, using the
   packet inductions of Relay.Fabric for this different predicate. -/

namespace Relay.Markers.Guard
open Bare Bare.Tree OutputGuard Input Rows Packets Compile Build
open Blocks (Version digit)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {x : Tree} {l : List Tree}
@[simp] theorem asOK (n : Nat) : All (a n) := reps aa n
@[simp] theorem bsOK (n : Nat) : All (b n) := reps bb n
@[simp] theorem ma (n : Nat) : All (mass A n) := same aa n
@[simp] theorem mb (n : Nat) : All (mass B n) := same bb n
theorem tileOK (h s k : Nat) : All (tile h s k) := by
  have v := make aa (reps aa s)
  have w := make bb (l:=mass B (h+s+1) ++ [G,B,op A (List.replicate s A)]) (by simp [v])
  simp [tile,w,reps bb,reps aa]
theorem digitOK (v : Version) (x : Bool) : All (digit v x) := by
  cases v with
  | relay => cases x <;> simp [digit,letters,tileOK]
  | balanced =>
    have w : OK (op B [B]) := make bb (by simp)
    have z : OK (op B [G,B]) := make bb (by simp)
    have d : OK (op B [op B [B]]) := make bb (by simp [w])
    have e : OK (op A [A]) := make aa (by simp)
    have f : OK (op A [op B [B]]) := make aa (by simp [w])
    cases x
    · exact cat.mpr ⟨cat.mpr ⟨cat.mpr ⟨cons.mpr ⟨make bb (by simp [w]),empty⟩,
        reps aa _⟩,cons.mpr ⟨make aa (by simp [f]),empty⟩⟩,reps aa _⟩
    · exact cat.mpr ⟨cat.mpr ⟨cat.mpr ⟨cons.mpr ⟨make aa (by simp [z]),empty⟩,
        reps aa _⟩,cons.mpr ⟨make aa (by simp [d,e]),empty⟩⟩,reps aa _⟩

theorem digits (v : Version) (w : List Bool) : All (w.flatMap (digit v)) := by
  induction w with
  | nil => exact empty
  | cons x w ih => rw [List.flatMap_cons]; exact cat.mpr ⟨digitOK v x,ih⟩
theorem leadOK (v : Version) (x : Bool) : All (lead v x) := by
  have h : OK (op A [A,A]) := make aa (by simp)
  cases v <;> cases x <;> simp [lead,h]
theorem emitOK (v : Version) (e : Edit) : OK (emitter v e) := by
  cases e <;> unfold emitter <;> apply make aa <;> simp [leadOK,digitOK]
theorem asked (i : Row) (pos gap : Nat) : All (ask i pos gap).front := by
  unfold ask
  dsimp only
  apply cons.mpr
  exact ⟨make bb (by simp),empty⟩
theorem lanes (v : Version) (old : Pc) (e : Action) (boot : Option Nat) (gap j : Nat) :
    All (lane v old e boot gap j).front := by
  unfold lane
  dsimp only
  exact cons.mpr ⟨make bb (by simp [emitOK]),bsOK _⟩

def Proper (ps : List Packet) := ∀ p ∈ ps, All p.front
theorem guarding (q : Pc) (pos gap : Nat) (t : List Row) :
    Proper (guards q pos gap t).1 := by
  induction t generalizing pos gap with
  | nil => intro p h; cases h
  | cons i t ih =>
    rw [guards]
    split
    · intro p h
      rcases List.mem_cons.mp h with rfl|u
      · exact asked _ _ _
      · exact ih _ _ p u
    · exact ih _ _
theorem plans (v : Version) (old : Pc) (e : Action) (boot : Option Nat) :
    Proper (plan v old e boot) := by
  intro p h
  unfold plan at h
  rcases List.mem_append.mp h with k|k
  · exact guarding _ _ _ _ p k
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp k
    exact lanes _ _ _ _ _ _
theorem padding (p : Packet) (first : Bool) (n : Nat) : All (pad p first n) := by
  cases first <;> simp [pad]
theorem changeOK (p : Packet) (h : All p.front) (n f : Nat) : All (adjusted p n f) := by
  have v (t : Nat) := make aa (ma t)
  unfold adjusted
  dsimp only
  split <;> simp [h,v]
theorem packed (ps : List Packet) (first : Bool) (n : Nat) (h : Proper ps) :
    All (pack first n ps).1 ∧ All (pack first n ps).2 := by
  induction ps generalizing first n with
  | nil => exact ⟨empty,empty⟩
  | cons p t ih =>
    have k := ih false (send p t) (fun q g => h q (List.mem_cons_of_mem _ g))
    exact ⟨cat.mpr ⟨padding p first n,k.1⟩,
      cat.mpr ⟨changeOK p (h p (by simp)) n (send p t),k.2⟩⟩
theorem write (v : Version) (old : Pc) (e : Action) : OK (writer v old e) :=
  make aa (cat.mpr (packed _ true 0 (plans v old e .none)))
theorem written (v : Version) (old : Pc) (e : Action) : writer v old e ≠ S :=
  makeNe A (by simp [A,BinaryShell.A]) _
theorem boot (v : Version) (n : Nat) : All (initial v n) := by
  have g : ∀ ps, Proper ps → All (ps.flatMap rawPacket) := by
    intro ps h
    induction ps with
    | nil => exact empty
    | cons p t ih =>
      rw [List.flatMap_cons]
      have k := h p (by simp)
      exact cat.mpr ⟨by simp [rawPacket,k],ih (fun q u => h q (List.mem_cons_of_mem _ u))⟩
  exact g _ (plans v .scan holds (some n))

theorem bank (v : Version) (r w : List Bool) : All (Compile.data v r w) := by
  simp [Compile.data,front,Compile.rear,romEnd,internal,boot,digits,tileOK]
theorem probeOK (w : List Bool) : OK (probe w) := by
  induction w with
  | nil => exact aa
  | cons b w ih =>
    cases b
    · exact appOK (unary ih) tee (by simp [T])
    · exact appOK (unary (unary ih)) eff (by simp [F])
theorem query (i : Row) (k : Nat) : OK (question i k) := by
  unfold question
  split
  · exact make bb (by simp)
  · exact probeOK _
theorem pencil (v : Version) (i : Row) : OK (pen v i) := by
  unfold pen
  split
  · exact aa
  · exact write _ _ _
  · exact appOK (unary (write _ _ _)) (write _ _ _) (written _ _ _)
theorem stampOK (i : Row) (h : OK x) : OK (stamp i x) := by
  have v : OK (if i.tag ∈ marks then app (app S x) (Boot.marker i.tag) else x) := by
    split
    · exact appOK (unary h) (Build.mark _) (by simp [Boot.marker])
    · exact h
  unfold stamp
  cases i.note with
  | none => exact v
  | some b => exact appOK (unary v) (tag b) (by simp [Lock.tag])
theorem saved (h : OK x) : OK (save x) :=
  appOK (unary (unary tee)) (unary (unary (inst h (l:=[T]) (by simp)))) (by simp [U])
theorem compiled (v : Version) (t : List Row) : OK (program v t) := by
  induction t with
  | nil => exact stop
  | cons i t ih =>
    rw [program,Compile.line]
    have right := appOK (triple atom) (unary (unary (stampOK i (pencil v i)))) (by simp [U])
    apply inst (query _ _)
    exact cons.mpr ⟨atom,cons.mpr ⟨saved ih,cons.mpr ⟨tee,cons.mpr ⟨atom,
      cons.mpr ⟨right,empty⟩⟩⟩⟩⟩

theorem compiledNe (v : Version) (t : List Row) : program v t ≠ S := by
  cases t <;> intro e <;> cases e
theorem loaded (v : Version) (r w : List Bool) :
    OK (Blocks.body v (store v r) w) ∧ Blocks.body v (store v r) w ≠ S := by
  have g : Blocks.body v (store v r) w =
      load (Compile.data v r w) (Orientation.bottom (controller v)) :=
    (concat (front v r ++ w.flatMap (digit v)) Compile.rear (Orientation.bottom (controller v))).symm
  rw [g]
  have ne (l : List Tree) (p : Tree) : load l (Orientation.bottom p) ≠ S := by
    cases l <;> intro e <;> cases e
  exact ⟨loadOK (bottom (compiled v rows) (compiledNe v rows)) (bank v r w),ne _ _⟩

open Free
theorem seed (p r : Tree) (h : OK p) (g : OK r) (n : r ≠ S) : safe (Boot.seed p r) := by
  have t := appOK tee (unary h) (by simp [U])
  have b := appOK (unary (unary aa)) t (by simp)
  have f := appOK (unary b) (Build.mark 0) (by simp [Boot.marker])
  exact (appOK f (appOK tee g n) (by simp)).1

theorem physical (v : Version) (r w : List Bool) {t : Tree}
    (h : Path (machine v r w) t) : safe t := by
  have start : safe (machine v r w) := by
    obtain ⟨g,n⟩ := loaded v r w
    unfold machine Compile.data
    rw [concat]
    exact seed _ _ (compiled v rows) g n
  generalize machine v r w = a at h start
  induction h with
  | nil => exact start
  | more e _ ih => exact ih (closed e start)

theorem subterm {a b : Tree} (p : Projection.PartOf a b) (h : safe a) : safe b := by
  induction p with
  | self => exact h
  | left _ ih => exact ih.1
  | right _ ih => exact ih.2.1

theorem silent (v : Version) (r w : List Bool) {t a b : Tree}
    (h : Path (machine v r w) t) (p : Projection.PartOf t a)
    (u : plain a) (e : Path a b) : note b = .none :=
  Markers.none (fun j => Markers.ignore j (forever e (subterm p (physical v r w h)) u))

#print axioms Relay.Markers.Guard.write
#print axioms Relay.Markers.Guard.bank
#print axioms Relay.Markers.Guard.compiled
#print axioms Relay.Markers.Guard.physical
#print axioms Relay.Markers.Guard.silent
end Relay.Markers.Guard
