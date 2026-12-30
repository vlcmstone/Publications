import F50TimeLaws
import F50PastInformation

/- All fields are at the same candidate, file, code and input. This
   module uses only public statements of the other components. -/
namespace Fixed50.Certification
open Bare Relay Physical
open Nat.Partrec (Code)
open Fixed50.Index (interpreter applyCode frame encodeAt)
open Fixed50.Result (tree)
open Fixed50.WordRoot (Program)
open Fixed50.Transcript (Denotes OneFile)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12288

def Multiway := ∀ {n : Nat} (q : Fin n) (M : ROM.Machine n) (z : Word),
  Conclusion.Network q M z

def Timing := ∀ {n : Nat} {q : Fin n} {T : Tape.TM n},
  Program q T interpreter → ∀ v, TimeScale.AtInput q T v (interpreter v)

def Claim :=
  (∀ w, seed w=outer (w.foldr bit Z) ∧
    SizeH.nodes (seed w)=1315029+648*w.length ∧ height (seed w)=4317+30*w.length) ∧
  ∃ (n : Nat) (T : Tape.TM n) (q : Fin n) (d u : Code),
    let p := file q (Blocks.twin T)
    Program q T interpreter ∧ Primrec₂ (encodeAt p) ∧
    Transport.Interface p d ∧ Exchange.Bidirectional p u ∧
    OneFile p ∧ BoundaryInfo.Cost p ∧
    (∀ c f, Denotes c f ↔ ∀ x, Recorded.Run q T c f x) ∧
    (∀ f : Word →. Word, Partrec f ↔ ∃ c : Code, ∀ x, Recorded.Run q T c f x)

variable {n : Nat} {q : Fin n} {T : Tape.TM n} {c : Code}
  {f : Word →. Word} {x : Word}

theorem timing (bank : Simulation.Laws) : Timing := by
  intro n q T s v
  exact TimeScale.inputUsing bank s v

theorem terminal (bank : Simulation.Laws) (time : Timing)
    (s : Program q T interpreter) (v y : Word) :
    y ∈ interpreter v ↔ Resolved.Complete q T v y := by
  have b := time s v
  constructor
  · intro h
    obtain ⟨d,j,t⟩ := (b.2 y).mp h
    have step := (s.source v (LinearBridge.literal y)).mpr ⟨y,h,rfl⟩
    obtain ⟨k,e,u⟩ := (LastClock.synchronized bank q (Blocks.twin T) (Standard.input v)
      (s.decoded v).active t.validation (w:=LinearBridge.literal y)).mp step
    subst j
    exact ⟨d,k,t,u⟩
  · rintro ⟨d,k,t,_⟩
    exact (b.2 y).mpr ⟨d,k+66,t⟩

theorem point (bank : Simulation.Laws) (multi : Multiway) (time : Timing)
    (s : Program q T interpreter) (l : OneFile (file q (Blocks.twin T)))
    (e : Denotes c f) (x : Word) : Recorded.Run q T c f x := by
  let v := frame c x
  have a := (l.2.1 c f).mp e x
  have atV : interpreter (frame c x)=f x := (Index.evalAt c x).trans (e x)
  have net := multi q (Blocks.twin T) (Standard.input v)
  have same : Candidate.SameSeed q T interpreter v :=
    ⟨Candidate.compiled q T v,Source.programLength q T,Physical.fold _,
     Observable.physicalSize _ _,s.load v,s.decoded v,net.guarantees⟩
  have idx : Conclusion.Indexed q T c f x :=
    ⟨same,Index.rebase (s.decoded _) atV,net,rfl,Index.indexedFold _ _ _,Index.indexedSize _ _ _⟩
  have acc : Accounted.Run q T c f x := by
    refine ⟨idx,a.1,?_⟩
    rw [← atV]
    exact time s v
  have r : Resolved.Run q T c f x := by
    refine ⟨acc,Resolved.optimum _ _ _,?_⟩
    rw [← atV]
    exact terminal bank time s v
  exact ⟨Sharp.extend r,a.2.1⟩

theorem assemble (bank : Simulation.Laws) (multi : Multiway) (time : Timing)
    (known : Transcript.Claim) : Claim := by
  obtain ⟨sizes,n,T,q,s,g,l⟩ := known
  let p := file q (Blocks.twin T)
  have codes : Index.AllCodes p := fun c x =>
    Index.rebase (s.decoded (frame c x)) (Index.evalAt c x)
  obtain ⟨d,a⟩ := Index.indexOf Description.computable
  obtain ⟨u,b⟩ := Exchange.back
  have same (c : Code) (f : Word →. Word) : Denotes c f ↔ ∀ x, Recorded.Run q T c f x := by
    refine ⟨fun e => point bank multi time s l e,?_⟩
    intro h x
    have k := (l.1 c x).2.2
    exact Part.ext (fun y => (k.2.1 y).trans ((h x).history y).symm)
  refine ⟨sizes,n,T,q,d,u,s,g,Transport.assemble ⟨codes,a⟩,Exchange.assemble codes b,
    l,BoundaryInfo.holds l,same,?_⟩
  intro f
  refine (l.2.2.2.1 f).trans ?_
  apply exists_congr
  intro c
  exact (l.2.1 c f).symm.trans (same c f)

end
#print axioms Fixed50.Certification.timing
#print axioms Fixed50.Certification.terminal
#print axioms Fixed50.Certification.point
#print axioms Fixed50.Certification.assemble
end Fixed50.Certification
