import F50Barrier
import F50Recall
import RelayQuietEnd

/- Independent C7. No simulation of a row or of a source program
   occurs in this derivation. Even an ill-formed program is recalled. -/
namespace Fixed50.Isolation
open Bare Bare.Tree Free Relay Physical
open Relay.Fibre (Live)
open Relay.Input (load I op A U D3)
open OutputGuard (T)
open LeftmostH (ar)
open Relay.Preserve (lastField dataPath padPath widthArgs loadPath)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {x a b t c : Tree} {p z : Word}

theorem line (ask h q x : Tree) : Live (app (Compile.line ask h q) x) :=
  Barrier.afterTwo (t:=ask) (l:=[T,S,app Orientation.W (U (U h))])
    (b:=Compile.save q) (by change 2 ≤ ar (app (app S _) T); simp [ar])
    (by simp [Compile.save]) S x

theorem suffix (r : List Line) (x : Tree) : Live (app (program r) x) := by
  cases r with
  | nil => exact (Fibre.never.ap _).ap _
  | cons i t => exact line _ _ _ _

theorem command (a x : Tree) (r : List Tree) (h : r≠[]) :
    Live (app (op a r) x) := by
  induction r generalizing a with
  | nil => contradiction
  | cons y r ih =>
    cases r with
    | nil =>
      exact Barrier.afterTwo (t:=a) (l:=[D3 y]) (b:=T)
        (by change 2 ≤ ar (app (app S _) (D3 y));simp [ar]) (by simp [T]) S x
    | cons z r => exact ih (I a [S,T,D3 y]) (by simp)

theorem write (s : Phase) (e : Action) (x : Tree) : Live (app (writer s e) x) := by
  have n : plan s e ≠ [] := by simp [plan]
  apply command
  intro h
  have t := (List.append_eq_nil_iff.mp h).2
  unfold parts at t
  cases k : plan s e with
  | nil => exact n k
  | cons q r => simp [k,Packets.pack,Packets.adjusted] at t

theorem shape (h : Path (Boot.seed c b) t) :
    ∃ (ys : List Tree) (u : Tree), Path b u ∧
      ((ys.length=2 ∧ args t []=ys++[BinaryShell.data u]) ∨
       (3≤ys.length ∧ args t []=ys++[Boot.pad u])) := by
  rcases Cone.splitPath h with k|⟨y,e,g⟩
  · change Rel ([BinaryShell.program c,Boot.marker 0] ++ [BinaryShell.data b]) (args t []) at k
    obtain ⟨ys,u,eq,len,p⟩ := lastField k
    obtain ⟨v,rfl,w⟩ := dataPath p
    exact ⟨ys,v,w,.inl ⟨len,eq⟩⟩
  · change some (app (BinaryShell.seed c b) (Boot.pad b)) = some y at e
    cases e
    have d := Returns.arm c b
    obtain ⟨v,w,rfl,f,k⟩ := Fibre.apart d g
    obtain ⟨u,rfl,j⟩ := padPath k
    refine ⟨args v [],u,j,.inr ⟨?_,?_⟩⟩
    · rw [widthArgs]
      exact (d.down f).wide
    · exact BinaryShell.argCat v [] [Boot.pad u]

def readChannel (x : Tree) :=
  (Extract.memory x).bind fun b => Recall.payload (Extract.cells b)

theorem unsplit {w : Word} (h : Path (seed w) t) : readChannel t = some w := by
  obtain ⟨ys,b,e,k⟩ := shape h
  obtain ⟨a,rfl,g⟩ := loadPath (Recall.protectedData w) e
  have m : Extract.memory t = some (load (data w) a) := by
    rcases k with ⟨l,u⟩|⟨l,u⟩
    · exact Extract.direct l u
    · exact Extract.padded l u
  rw [readChannel,m,Option.bind_some,Extract.cellsLoad _ (Extract.capNe g),Recall.readCells]

theorem separated {w v : Word} (h : Path (seed w) t) (k : Path (seed v) t) : w=v :=
  Option.some.inj ((unsplit h).symm.trans (unsplit k))

theorem twins {s : Phase} {e f : Action} {u a b : Tree}
    (l : Path (app (writer s e) u) a) (r : Path (app (writer s f) u) b)
    (tail : List Tree) :
    Fibre.Live a ∧ Fibre.Live b ∧
    ∀ x, Path (Service.duo a b tail) x ↔
      ∃ i j v, x=Service.duo i j v ∧ Path a i ∧ Path b j ∧ Rel tail v := by
  have left := (write s e u).down l
  refine ⟨left,(write s f u).down r,?_⟩
  intro x
  refine ⟨Fibre.pair left,?_⟩
  rintro ⟨i,j,v,rfl,h,g,p⟩
  exact under (h.pair g) p

theorem «recall» (h : Path (seed (channel p z)) t) :
    Recall.readRaw t = some (p,z) := by
  obtain ⟨ys,b,e,k⟩ := shape h
  obtain ⟨a,rfl,g⟩ := loadPath (Recall.protectedData (channel p z)) e
  apply Recall.decoded g
  rcases k with ⟨l,u⟩|⟨l,u⟩
  · exact Extract.direct l u
  · exact Extract.padded l u

theorem disjoint {q y : Word} (h : Path (seed (channel p z)) t)
    (k : Path (seed (channel q y)) t) : p=q ∧ z=y :=
  Prod.mk.inj (Option.some.inj ((«recall» h).symm.trans («recall» k)))

#print axioms Fixed50.Isolation.line
#print axioms Fixed50.Isolation.suffix
#print axioms Fixed50.Isolation.command
#print axioms Fixed50.Isolation.write
#print axioms Fixed50.Isolation.shape
#print axioms Fixed50.Isolation.unsplit
#print axioms Fixed50.Isolation.separated
#print axioms Fixed50.Isolation.twins
#print axioms Fixed50.Isolation.recall
#print axioms Fixed50.Isolation.disjoint
end Fixed50.Isolation
