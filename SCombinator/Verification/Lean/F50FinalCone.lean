import F50Seam
import F50LiveHead
import RelayQuietEnd

/- The whole free cone on which the beacon is on is a product. In
   head and leftmost-outermost time only its clock evolves. -/
namespace Fixed50.FinalCone
open Bare Bare.Tree Relay Free
open Beacon (flag On)
open OutputGuard (J)
open Contract (chain)
open Fixed50.Seam (Pieces Valid Below assemble inspect)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {a b t z : Tree} {i j : Nat} {r : List Tree} {w : List Bool}

def origin (z : Tree) (r : List Tree) : Pieces := ⟨J,z,r⟩
def atEnd (z : Tree) (r : List Tree) := assemble (origin z r)
def read (t : Tree) := (inspect t).map fun u => Lock.read u.notes
def argument (t : Tree) := (inspect t).map Pieces.carrier

theorem valid (e : flag ∉ r) (z : Tree) : Valid (origin z r) := ⟨Fibre.never,e⟩

theorem notes (g : Beacon.Notes r w) (z : Tree) :
    Beacon.Notes (Start.request z :: r) w :=
  ⟨.admin _ (fun _ q => Start.silent z q) g.1,
    fun h => (List.mem_cons.mp h).elim (fun k => by cases k) g.2⟩

/-- This is an equality of cones, including terms reached by premature
    internal contractions before the first head signal. -/
theorem illuminated (p : Beacon.Trace i a (atEnd z r)) (t : Tree) :
    Path a t ∧ On t ↔ Path (atEnd z r) t := by
  constructor
  · exact fun h => Beacon.done p h.1 h.2
  · intro h
    have e : On (atEnd z r) := Beacon.suffixOn Fibre.never.wide _
    have f := (Beacon.pull _ _ e).mpr p.base.endAt
    exact ⟨(Free.path f).trans h,Beacon.remain h⟩

theorem product (p : Beacon.Trace i a (atEnd z r)) (g : Beacon.Notes r w) (t : Tree) :
    Path a t ∧ On t ↔
      ∃! c, Below (origin z r) c ∧ t = assemble c := by
  exact (illuminated p t).trans (Seam.exactCone (valid g.2 z))

theorem recover (g : Beacon.Notes r w) (h : Path (atEnd z r) t) :
    read t = some w ∧ Durable.read t = w ∧
      ∃ u, Path z u ∧ argument t = some u := by
  obtain ⟨c,q,_,f⟩ := Seam.separate (valid g.2 z) h
  have v : Lock.read c.notes = w := Seam.localRead g.1 q
  exact ⟨by simp only [read,f,Option.map_some,v],
    Durable.forever (Beacon.marked (notes g z)) h,
    c.carrier,q.2.1,by rewrite [argument,f]; rfl⟩

/-- Every reduct of the carrier is actually attained while the clock and
    the other arguments remain at their original values. -/
theorem range (g : Beacon.Notes r w) (u : Tree) :
    Path z u ↔ ∃ t, Path (atEnd z r) t ∧ argument t = some u := by
  constructor
  · intro h
    have q : Below (origin z r) (origin u r) := ⟨.nil _,h,same r⟩
    exact ⟨atEnd u r,Seam.realize q,
      by rewrite [argument,atEnd,Seam.inverse (a:=origin u r) g.2]; rfl⟩
  · rintro ⟨t,h,v⟩
    obtain ⟨b,q,e⟩ := (recover g h).2.2
    exact Option.some.inj (e.symm.trans v) ▸ q

theorem advance (e : orbit a i = some (atEnd z r)) (f : orbit J j = some b) :
    orbit a (i+j) = some (assemble ⟨b,z,r⟩) ∧
    LeftmostH.iter a (i+j) = some (assemble ⟨b,z,r⟩) :=
  LiveHead.together (r:=flag :: Start.request z :: r) Fibre.never e f

theorem unchanged (g : Beacon.Notes r w) (e : orbit a i = some (atEnd z r)) (j : Nat) :
    ∃ b t, orbit J j = some b ∧ orbit a (i+j) = some t ∧ LeftmostH.iter a (i+j) = some t ∧
      inspect t = some ⟨b,z,r⟩ ∧ argument t = some z ∧ read t = some w := by
  obtain ⟨b,f⟩ := Fibre.never j
  obtain ⟨s,o⟩ := advance e f
  have v := Seam.inverse (a:=⟨b,z,r⟩) g.2
  have h := Lock.stable g.1 (Free.same _)
  exact ⟨b,_,f,s,o,v,by rewrite [argument,v]; rfl,by simp only [read,v,Option.map_some,h]⟩

/-- The sixth argument is the flag only at the first instant of this
    comparison. One step later it is already the request. -/
theorem drift (z : Tree) (r : List Tree) :
    (args (atEnd z r) [])[5]? = some flag ∧
    ∃ u, H (atEnd z r) = some u ∧ LeftmostH.L (atEnd z r) = some u ∧
      (args u [])[4]? = some flag ∧ (args u [])[5]? = some (Start.request z) ∧
      (args u [])[5]? ≠ some flag := by
  let l := flag :: Start.request z :: r
  let u := chain OutputGuard.first l
  have h : H J = some OutputGuard.first := rfl
  have d : (args u [])[5]? = some (Start.request z) := by
    change (args (chain OutputGuard.first l) [])[5]? = _
    rewrite [Contract.argsChain,List.append_nil]; rfl
  refine ⟨?_,u,(Growth.delta h l).1,LeftmostH.carry J _ Fibre.never.wide rfl l,?_,d,?_⟩
  · change (args (chain J l) [])[5]? = some flag
    rewrite [Contract.argsChain,List.append_nil]; rfl
  · change (args (chain OutputGuard.first l) [])[4]? = some flag
    rewrite [Contract.argsChain,List.append_nil]; rfl
  · rw [d]
    intro e
    cases e

#print axioms Fixed50.FinalCone.valid
#print axioms Fixed50.FinalCone.notes
#print axioms Fixed50.FinalCone.illuminated
#print axioms Fixed50.FinalCone.product
#print axioms Fixed50.FinalCone.recover
#print axioms Fixed50.FinalCone.range
#print axioms Fixed50.FinalCone.advance
#print axioms Fixed50.FinalCone.unchanged
#print axioms Fixed50.FinalCone.drift
end Fixed50.FinalCone
