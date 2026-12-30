import F50LastFlag
import F50ReceiptRoot

/- Instantiation on the signalled cone of the actual file and data. -/
namespace Fixed50.TerminalView
open Bare Bare.Tree Relay Physical Free
open Beacon (On)
open Fixed50.FinalCone (atEnd argument origin)
open Fixed50.Receipt (First account extract)
open Fixed50.ReceiptRoot (Replay)
open Fixed50.Result (tree)
open Fixed50.Seam (Below assemble)
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 12288

variable {p z x y : Word} {a t u : Tree} {i n : Nat} {q : Fin n} {T : Tape.TM n}
  {f : Word →. Word}

def read (u : Tree) := (LastFlag.answer u).map Standard.out

theorem form (e : First (seed (channel p z)) i t) (v : Replay p z t) :
    ∃ r, t = atEnd (extract t) r ∧ Beacon.Notes r (account t).out := by
  obtain ⟨_,js,b,_,stop,m,_,o⟩ := v
  have j := ExactMemory.join (Price.quiet (loading p z).1) m
  obtain ⟨_,a,g,_,_,_,l,h,d⟩ := Receipt.contents j stop
  have eq := (Receipt.unique e g).2
  rw [o,eq]
  let w := channel p z
  let body := Safety.body w
  have k := Boot.appendNotes (BinaryShell.appendNotes d controller body) 0 (BinaryShell.data body)
  refine ⟨_,?_,k⟩
  refine h.trans ?_
  change Price.wrapped w (Safety.cursor [] (extract a) l) =
    Contract.chain (app (program []) (Start.request (extract a)))
      ((l ++ [BinaryShell.residue controller body]) ++ [Boot.pad body])
  rewrite [Beacon.chainAppend,Beacon.chainAppend]; rfl

theorem suffix (e : First (seed (channel p z)) i t) (v : Replay p z t) :
    ∃ r, Beacon.Trace i (seed (channel p z)) (atEnd (extract t) r) ∧
      Beacon.Notes r (account t).out ∧
      (∀ u, Path (seed (channel p z)) u ∧ On u ↔
        ∃! c, Below (origin (extract t) r) c ∧ u = assemble c) ∧
      ∀ b, Path (extract t) b ↔
        ∃ u, Path (seed (channel p z)) u ∧ On u ∧ argument u = some b := by
  obtain ⟨r,h,d⟩ := form e v
  have g : Beacon.Trace i (seed (channel p z)) (atEnd (extract t) r) :=
    Eq.mp (congrArg (Beacon.Trace i (seed (channel p z))) h) e.1.1
  refine ⟨r,g,d,FinalCone.product g d,fun b => ?_⟩
  rw [FinalCone.range (z:=extract t) d b]
  apply exists_congr
  intro u
  rw [← FinalCone.illuminated g u,and_assoc]

theorem silent (g : ¬ On u) : read u = none := by
  cases h : LastFlag.answer u with
  | none => rewrite [read,h]; rfl
  | some _ => exact (g (LastFlag.sound h)).elim

theorem coincidence (s : WordRoot.Program q T f) (x : Word)
    (g : Path (tree (file q (Blocks.twin T)) x) u) : read u = Observable.read u := by
  let p := file q (Blocks.twin T)
  by_cases on : On u
  · have ans := (Observable.readAt u (Standard.out (Interfaces.stream u))).mpr ⟨on,rfl⟩
    have d := ((s.decoded x).unrestricted _).mpr ⟨u,g,ans⟩
    have cert := ReceiptRoot.verified s
    obtain ⟨k,b,e,_⟩ := (cert.1 x _).mp d
    obtain ⟨r,j,m,_⟩ := suffix (p:=p) (z:=Standard.input x) e (cert.2 x k b e).1
    have h := (FinalCone.illuminated j u).mp ⟨g,on⟩
    obtain ⟨value,w⟩ := LastFlag.complete m h
    have out := (Interfaces.exactRead u).symm.trans w
    rewrite [ans,out,read,value]; rfl
  · exact (silent on).trans ((Observable.absent u).mpr on).symm

theorem paths (s : WordRoot.Program q T f) (x y : Word) :
    let a := tree (file q (Blocks.twin T)) x
    (y ∈ f x ↔ ∃ t, Path a t ∧ read t = some y) ∧
    (∀ t, Path a t → read t = some y → ∀ u, Path t u → read u = some y) ∧
    ∀ i, read (Observable.state a i) = Observable.decodeBits (Observable.bits a i) := by
  let c := s.decoded x
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [c.unrestricted y]
    apply exists_congr
    intro b
    exact and_congr_right (fun g => by rw [coincidence s x g])
  · intro b g h u r
    rw [coincidence s x g] at h
    rw [coincidence s x (g.trans r)]
    exact c.persistent b y g h u r
  · intro i
    exact (coincidence s x (Free.path (Observable.trajectory c.active i).1)).trans
      (c.agreement i)

end

#print axioms Fixed50.TerminalView.form
#print axioms Fixed50.TerminalView.suffix
#print axioms Fixed50.TerminalView.silent
#print axioms Fixed50.TerminalView.coincidence
#print axioms Fixed50.TerminalView.paths
end Fixed50.TerminalView
