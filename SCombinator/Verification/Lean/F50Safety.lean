import F50Layers

namespace Fixed50.Safety
open Bare Bare.Tree OutputGuard Relay Input Well Physical
open Packets (Packet a b rawPacket)
open Drive (Big)
open Bank (Wide)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def bootPlan :=
  let g := guards .load 0 0 rows
  g.1 ++ (List.range 5).map (fun j => lane .load (.old .keep)
    (off .load 5 - off .load j + Packets.displacement j 0) g.2 j)
def Proper (ps : List Packet) := ∀ p ∈ ps, All p.front ∧ Wide p.front

theorem emitOK (e : Edit) : OK (emitter e) := by
  cases e with
  | old e => exact Fabric.emitOK .balanced e
  | two => exact Fabric.emitOK .balanced .keep

theorem asked (i : Line) (pos gap : Nat) :
    All (ask i pos gap).front ∧ Wide (ask i pos gap).front := by
  refine ⟨?_,by simp [ask]⟩
  unfold ask
  dsimp only
  exact cons.mpr ⟨make bb (by simp),empty⟩
theorem lanes (p : Phase) (e : Edit) (n gap j : Nat) :
    All (lane p e n gap j).front ∧ Wide (lane p e n gap j).front := by
  refine ⟨?_,by simp [lane]⟩
  unfold lane
  dsimp only
  exact cons.mpr ⟨make bb (by simp [emitOK]),Fabric.bsOK _⟩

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
theorem plans (p : Phase) (e : Action) : Fabric.Proper (plan p e) := by
  intro t h
  unfold plan at h
  rcases List.mem_append.mp h with u|u
  · exact (guarding _ _ _ _ t u).1
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp u
    exact (lanes _ _ _ _ _).1
theorem write (p : Phase) (e : Action) : Big (writer p e) :=
  ⟨make aa (cat.mpr (Fabric.packed _ true 0 (plans p e))),Bank.opA _⟩
theorem boot : All initial ∧ Wide initial := by
  have g : Proper bootPlan := by
    intro t h
    unfold bootPlan at h
    rcases List.mem_append.mp h with u|u
    · exact guarding _ _ _ _ t u
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp u
      exact lanes _ _ _ _ _
  change All (bootPlan.flatMap rawPacket) ∧ Wide (bootPlan.flatMap rawPacket)
  constructor
  · intro x e
    obtain ⟨t,h,v⟩ := List.mem_flatMap.mp e
    exact (show All (rawPacket t) by simp [rawPacket,(g t h).1]) x v
  · intro x e
    obtain ⟨t,h,v⟩ := List.mem_flatMap.mp e
    exact (show Wide (rawPacket t) by simp [rawPacket,(g t h).2]) x v

theorem allData (w : Word) : All (data w) := by
  simp [data,front,back,Compile.rear,Compile.romEnd,Compile.internal,boot.1,digits,
    Fabric.digits,Fabric.tileOK]
theorem large (w : Word) : Machine.Large (data w) := by
  have k : Wide (data w) := by
    simp [data,front,back,Compile.rear,Compile.romEnd,Compile.internal,boot.2,digits]
  exact fun _ e => ⟨allData w _ e,k _ e⟩

/-- Only tag and note are used by stamp, marker and note. This projection
    has no row semantics and is never used for a question or a writer. -/
def metadata (i : Line) : Rows.Row := ⟨i.tag,.probe,0,[],0,i.note,0⟩
theorem query (i : Line) (k : Nat) : Big (question i k) := by
  unfold question
  split
  · exact ⟨make bb (by simp),Bank.opB _⟩
  · exact ⟨Fabric.probeOK _,by intro j; cases j⟩
theorem pencil (i : Line) : Big (pen i) := by
  unfold pen
  split
  · exact Engine.base
  · exact write _ _
  · exact ⟨appOK (unary (write _ _).1) (write _ _).1 (write _ _).2,by simp⟩
theorem broad (i : Line) : Big (stamp i (pen i)) := by
  refine ⟨Fabric.stampOK (metadata i) (pencil i).1,?_⟩
  unfold stamp
  cases i.note with
  | none =>
    dsimp only
    split
    · simp
    · exact (pencil i).2
  | some b => intro e; cases e

theorem compiled (t : List Line) : OK (program t) := by
  induction t with
  | nil => exact stop
  | cons i t ih =>
    rw [program,Compile.line]
    have right := appOK (triple atom) (unary (unary (broad i).1)) (by simp [U])
    apply inst (query _ _).1
    exact cons.mpr ⟨atom,cons.mpr ⟨Fabric.saved ih,cons.mpr ⟨tee,cons.mpr ⟨atom,
      cons.mpr ⟨right,empty⟩⟩⟩⟩⟩
theorem prog (t : List Line) : Big (program t) := by
  exact ⟨compiled t,by cases t <;> intro e <;> cases e⟩

def body (w : Word) := load (data w) (Orientation.bottom controller)
def core (w : Word) := BinaryShell.core controller (body w)
def firstArg (w : Word) := BinaryShell.firstArg controller (body w)
def cursor (t : List Line) (z : Tree) (l : List Tree) :=
  Contract.chain (app (program t) (Start.request z)) l

theorem loaded (w : Word) : Big (body w) := by
  have ne (l : List Tree) (p : Tree) : load l (Orientation.bottom p) ≠ S := by
    cases l <;> intro e <;> cases e
  exact ⟨loadOK (bottom (compiled rows) (prog rows).2) (allData w),ne _ _⟩
theorem head (w : Word) : Big (firstArg w) :=
  ⟨Well.firstArg (compiled rows) (loaded w).1 (loaded w).2,by simp [firstArg,BinaryShell.firstArg]⟩
theorem valid (w : Word) : Clean.Good (core w) :=
  good (appOK aa (head w).1 (head w).2)
theorem beginAt (w : Word) :
    ∃ l, Beacon.Notes l [] ∧ Beacon.Trace 10 (core w) (cursor rows (firstArg w) l) ∧
      Clean.Good (cursor rows (firstArg w) l) :=
  ⟨_,Start.quiet _ _ (compiled rows) (loaded w).1 (loaded w).2,
    Clean.trace (valid w) (Start.ten _ _)⟩

#print axioms Fixed50.Safety.write
#print axioms Fixed50.Safety.boot
#print axioms Fixed50.Safety.allData
#print axioms Fixed50.Safety.large
#print axioms Fixed50.Safety.broad
#print axioms Fixed50.Safety.prog
#print axioms Fixed50.Safety.loaded
#print axioms Fixed50.Safety.valid
#print axioms Fixed50.Safety.beginAt
end Fixed50.Safety
