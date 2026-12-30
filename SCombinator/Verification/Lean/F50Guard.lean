import F50Safety
import RelayGuard

/- Protection of all long keys for the 50-line grid. No evaluation
   of a successful path is used to establish the syntax invariant. -/
namespace Fixed50.Guard
open Bare Bare.Tree OutputGuard Relay Physical Input
open Relay.Markers
open Relay.Markers.Build
open Relay.Markers.Guard (Proper packed bsOK tileOK probeOK saved stampOK)
open Relay.Packets (Packet rawPacket)
open Safety (bootPlan)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

theorem emitOK (e : Edit) : OK (emitter e) := by
  cases e with
  | old e => exact Markers.Guard.emitOK .balanced e
  | two => exact Markers.Guard.emitOK .balanced .keep

theorem asked (i : Line) (pos gap : Nat) :
    All (ask i pos gap).front := by
  unfold ask
  dsimp only
  exact cons.mpr ⟨make bb (by simp),empty⟩
theorem lanes (p : Phase) (e : Edit) (n gap j : Nat) :
    All (lane p e n gap j).front := by
  unfold lane
  dsimp only
  exact cons.mpr ⟨make bb (by simp [emitOK]),Markers.Guard.bsOK _⟩

theorem guarding (q : Phase) (pos gap : Nat) (t : List Line) :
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
theorem plans (p : Phase) (e : Action) : Markers.Guard.Proper (plan p e) := by
  intro t h
  unfold plan at h
  rcases List.mem_append.mp h with u|u
  · exact (guarding _ _ _ _ t u)
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp u
    exact (lanes _ _ _ _ _)
theorem write (p : Phase) (e : Action) : OK (writer p e) :=
  make aa (cat.mpr (packed _ true 0 (plans p e)))
theorem written (p : Phase) (e : Action) : writer p e ≠ S := (Safety.write p e).2
theorem boot : All initial := by
  have g : Proper bootPlan := by
    intro t h
    unfold bootPlan at h
    rcases List.mem_append.mp h with u|u
    · exact guarding _ _ _ _ t u
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp u
      exact lanes _ _ _ _ _
  have f : ∀ ps, Proper ps → All (ps.flatMap rawPacket) := by
    intro ps h
    induction ps with
    | nil => exact empty
    | cons p t ih =>
      rw [List.flatMap_cons]
      have k := h p (by simp)
      exact cat.mpr ⟨by simp [rawPacket,k],ih (fun q u => h q (List.mem_cons_of_mem _ u))⟩
  exact f bootPlan g
theorem bank (w : Word) : All (data w) := by
  simp [data,front,back,Compile.rear,Compile.romEnd,Compile.internal,boot,
    Physical.digits,Markers.Guard.digits,tileOK]
theorem query (i : Line) (k : Nat) : OK (question i k) := by
  unfold question
  split
  · exact make bb (by simp)
  · exact probeOK _
theorem pencil (i : Line) : OK (pen i) := by
  unfold pen
  split
  · exact aa
  · exact write _ _
  · exact appOK (unary (write _ _)) (write _ _) (written _ _)

theorem compiled (t : List Line) : OK (program t) := by
  induction t with
  | nil => exact stop
  | cons i t ih =>
    rw [program,Compile.line]
    have right := appOK (triple atom) (unary (unary (stampOK (Safety.metadata i) (pencil i)))) (by simp [U])
    apply inst (query _ _)
    exact cons.mpr ⟨atom,cons.mpr ⟨saved ih,cons.mpr ⟨tee,cons.mpr ⟨atom,
      cons.mpr ⟨right,empty⟩⟩⟩⟩⟩
theorem ownerSafe (w : Word) : Markers.safe (seed w) :=
  Markers.Guard.seed _ _ (compiled rows)
    (loadOK (bottom (compiled rows) (Safety.prog rows).2) (bank w)) (Safety.loaded w).2

theorem physical (w : Word) {t : Tree} (h : Free.Path (seed w) t) : Markers.safe t := by
  have start := ownerSafe w
  generalize seed w = a at h start
  induction h with
  | nil => exact start
  | more e _ ih => exact ih (Markers.closed e start)

#print axioms Fixed50.Guard.boot
#print axioms Fixed50.Guard.write
#print axioms Fixed50.Guard.compiled
#print axioms Fixed50.Guard.bank
#print axioms Fixed50.Guard.physical
end Fixed50.Guard
