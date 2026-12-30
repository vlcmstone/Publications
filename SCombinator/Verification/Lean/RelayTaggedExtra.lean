import RelayTaggedHistory
import RelayDirectRead

/- A candidate is consulted only with a suffix that cannot interrupt
   its first open observation. A flag is harmless for an immediate pair. -/
namespace Relay.Tagged
open Bare Bare.Tree Contract Free Term
open Markers (note)
open Early (Kept Clear Opened Seek)
open Look (scan arms)
open Fibre (Live)
open LeftmostH (ar)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {x y z a b : Tree} {d : Term} {l s : List Tree}

def Allowed (x : Tree) (l : List Tree) :=
  Silent l ∧ (Opened x ∨ Beacon.flag∉l)

theorem on (x : Tree) (l : List Tree) (k : 2≤ar x) :
    Beacon.On (chain x l) ↔ Beacon.On x ∨ Beacon.flag∈l := by
  have g : args (chain x l) []=args x []++l := by
    rw [Forest.col]
    exact BinaryShell.argCat x [] l
  unfold Beacon.On
  rw [g,List.drop_append_of_le_length (by rw [DirectRead.columnSize];exact k),List.mem_append]

theorem clearPrefix (k : 2≤ar x) (d : Clear (chain x l)) :
    Clear x ∧ Beacon.flag∉l := by
  obtain ⟨a,b⟩ := d
  rw [on _ _ k] at b
  exact ⟨⟨(noneAlong a).1,fun e => b (.inl e)⟩,fun e => b (.inr e)⟩

theorem arity (e : H x=some y) : 2≤ar x := by
  apply Classical.byContradiction
  intro g
  have f := (LeftmostH.inactive x (by omega)).1
  rw [f] at e
  contradiction

theorem extendSeek (p : Seek x y) (m : Opened y) (e : Allowed x l) :
    Seek (chain x l) (chain y l) ∧ Opened (chain y l) := by
  have u : Opened (chain y l) := by unfold Opened;rw [along e.1];exact m
  refine ⟨?_,u⟩
  induction p with
  | stop => exact .stop (Early.Ready.stop (.inr (.inl u)))
  | @more x a y d k p ih =>
    have n : Beacon.flag∉l := e.2.resolve_left (fun f => Early.Ready.stop (.inr (.inl f)) d)
    refine .more ⟨?_,?_⟩ (Growth.delta k l).1 (ih m ⟨e.1,.inr n⟩ u)
    · rw [along e.1];exact d.1
    · rw [on _ _ (arity k)]
      exact fun q => q.elim d.2 n

theorem recoverSeek (p : Seek (chain x l) y) (m : Opened y) (e : Silent l)
    (g : Live x) :
    Allowed x l ∧ ∃ t, Seek x t ∧ Opened t ∧ y=chain t l := by
  generalize eq : chain x l=w at p
  induction p generalizing x with
  | stop =>
    subst_vars
    have u : Opened x := by unfold Opened at m;rw [along e] at m;exact m
    exact ⟨⟨e,.inl u⟩,_,.stop (Early.Ready.stop (.inr (.inl u))),u,rfl⟩
  | @more w a b c k p ih =>
    subst w
    obtain ⟨d,v,_⟩ := Fibre.peel (g 1)
    rw [(Growth.delta v l).1] at k
    cases k
    obtain ⟨f,n⟩ := clearPrefix (Nat.le_trans (by decide : 2≤3) g.wide) c
    obtain ⟨_,t,h,j,rfl⟩ := ih m (g.down (.more (headStep v) (.nil _))) rfl
    exact ⟨⟨e,.inr n⟩,_,.more f v h,j,rfl⟩

#print axioms Relay.Tagged.on
#print axioms Relay.Tagged.clearPrefix
#print axioms Relay.Tagged.arity
#print axioms Relay.Tagged.extendSeek
#print axioms Relay.Tagged.recoverSeek
end Relay.Tagged
