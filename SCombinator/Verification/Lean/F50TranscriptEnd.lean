import F50Transcript

/- Statements for a prescribed code, not just for some equivalent program.
   In particular the code is unchanged if one forgets all observations
   except one of the compact transducers. -/
namespace Fixed50.Transcript
open Bare Relay Physical
open Nat.Partrec (Code)
open Fixed50.Index (interpreter applyCode frame encodeAt)
open Fixed50.Result (tree)
open Fixed50.WordRoot (SourceLaw Program)
open Fixed50.Compact (Chosen Reports Device)
open Fixed50.Recorded (Visible)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12288

def Answers (p : Word) (c : Code) (x : Word) (r : Part Word) :=
  let v := frame c x
  let a := tree p v
  Single.Facts a r ∧
  (∀ y, y ∈ r ↔ ∃! i, Visible a p v y i) ∧
  ∀ k : Device, Chosen k → ∀ y, y ∈ r ↔ Reports k a y

def Denotes (c : Code) (f : Word →. Word) := ∀ x, applyCode c x = f x

def OneFile (p : Word) :=
  (∀ c x, Index.number (frame c x)=c ∧ Index.rest (frame c x)=x ∧
    Answers p c x (applyCode c x)) ∧
  (∀ c f, Denotes c f ↔ ∀ x, Answers p c x (f x)) ∧
  (∀ c f (k : Device), Chosen k → (Denotes c f ↔
    ∀ x y, y ∈ f x ↔ Reports k (tree p (frame c x)) y)) ∧
  (∀ f : Word →. Word, Partrec f ↔ ∃ c, ∀ x, Answers p c x (f x)) ∧
  (∀ k : Device, Chosen k → ∀ f : Word →. Word,
    Partrec f ↔ ∃ c : Code, ∀ x y, y ∈ f x ↔ Reports k (tree p (frame c x)) y) ∧
  (∀ f : Word →. Word, Partrec f ↔ ∃ c : Code, ∀ x y, y ∈ f x ↔
    ∃! i, Visible (tree p (frame c x)) p (frame c x) y i)

def Claim :=
  (∀ w, seed w=outer (w.foldr bit Z) ∧
    SizeH.nodes (seed w)=1315029+648*w.length ∧ height (seed w)=4317+30*w.length) ∧
  ∃ (n : Nat) (T : Tape.TM n) (q : Fin n),
    let p := file q (Blocks.twin T)
    Program q T interpreter ∧ Primrec₂ (encodeAt p) ∧ OneFile p

variable {n : Nat} {q : Fin n} {T : Tape.TM n}

theorem together (bank : Simulation.Laws) (s : Program q T interpreter) (c : Code) (x : Word) :
    Answers (file q (Blocks.twin T)) c x (applyCode c x) := by
  let v := frame c x
  rw [← Index.evalAt]
  have h := joint bank s v
  refine ⟨?_, event bank s v, fun _ k _ => Compact.reads h k⟩
  refine ⟨Nine.correct (f:=interpreter) (p:=file q (Blocks.twin T)) s.raw v,h,
    ?_,?_,Single.onRecord h,(s.decoded v).divergence⟩
  · intro y
    rw [← h.early]
    exact Measured.graph _ _
  · intro y
    rw [← h.complete]
    exact TotalReader.graph _ _

theorem atFile (bank : Simulation.Laws) (s : Program q T interpreter) :
    OneFile (file q (Blocks.twin T)) := by
  let p := file q (Blocks.twin T)
  have a : ∀ c x, Answers p c x (applyCode c x) := together bank s
  have same (c : Code) (f : Word →. Word) : Denotes c f ↔ ∀ x, Answers p c x (f x) := by
    constructor
    · intro e x
      rw [← e x]
      exact a c x
    · intro g x
      exact Part.ext (fun y => ((a c x).2.1 y).trans ((g x).2.1 y).symm)
  refine ⟨fun c x => ⟨(Index.recover c x).1,(Index.recover c x).2,a c x⟩,
    same,?_,?_,fun _ k f => Compact.universal (fun c x => (a c x).1.common) f k,
    graph bank s⟩
  · intro c f k ok
    constructor
    · exact fun h x => ((same c f).mp h x).2.2 k ok
    · intro h x
      exact Part.ext (fun y => ((a c x).2.2 k ok y).trans (h x y).symm)
  · intro f
    rw [Index.allPrograms]
    apply exists_congr
    intro c
    rw [← same]
    unfold Denotes
    apply forall_congr'
    intro x
    rw [Index.evalAt]

theorem ofLaws (bank : Simulation.Laws) : Claim := by
  obtain ⟨n,q,M,g⟩ := LinearBridge.linearPost Index.interpreterRec
  let T := PostBridge.compile M
  let a := PostBridge.base q
  have s : Program a T interpreter := by
    apply lift bank
    intro x w
    exact (Input.bridge M q (LinearBridge.literal x) w).symm.trans (g x w)
  exact ⟨fun w => ⟨Physical.fold w,Physical.measures w⟩,n+n,T,a,s,Index.joint _,atFile bank s⟩

end
#print axioms Fixed50.Transcript.together
#print axioms Fixed50.Transcript.atFile
#print axioms Fixed50.Transcript.ofLaws
end Fixed50.Transcript
