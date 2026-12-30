import RouteCount
namespace RouteAvoid
open Bare Bare.Tree OutputGuard LeftmostH Free Inner Beacon BeaconInner
open RouteCount BinaryCount
set_option maxHeartbeats 2400000
set_option maxRecDepth 11000
def Shielded (u : Tree) := ∃ a b d, u = app (app (app S a) b) d ∧ Busy d
theorem innerPair (a b : Tree) (h : root (app a b) = none ∨ pi b ≠ none) :
    round (app a b) = app (round a) (round b) := by
  unfold round
  rw [pi]
  cases x : pi a <;> cases y : pi b <;> try rfl
  rw [h.resolve_right (fun k => k y)]; rfl

theorem advance {a : Tree} (p : Shielded a) :
    ¬On a ∧ pi a ≠ none ∧ Shielded (round a) := by
  obtain ⟨x,y,d,rfl,t⟩ := p
  obtain ⟨g,f⟩ := infinite t
  refine ⟨?_,?_,round x,round y,round d,?_,f⟩
  · change flag ∉ [d]
    simp only [List.mem_singleton]
    intro h; subst d; exact g rfl
  · rw [pi]
    cases h : pi d
    · contradiction
    · cases pi (app (app S x) y) <;> simp
  · rw [innerPair _ _ (.inr g),innerPair (app S x) y (.inl rfl),innerPair S x (.inl rfl)]
    rfl

theorem busyPlug (w : Routes60.Wd) {d : Tree} (p : Busy d) : Busy (plug w d) := by
  induction w with
  | nil => exact p
  | cons _ _ ih => exact .r (.r (.r ih))
theorem busyChain (w : List Bool) {d : Tree} (p : Busy d) : Busy (chain d w) := by
  induction w with
  | nil => exact p
  | cons b _ ih => exact busyPlug (block b) ih

theorem initial {p : Tree} (g : Busy p) (w : List Bool) : Shielded (RouteCount.seed p w) := by
  exact ⟨_,_,_,rfl,.r (busyChain w (busyPlug suffix (.r (.r (.l (.r (.r g)))))))⟩

theorem misses {p : Tree} (g : Busy p) (w : List Bool) (i : Nat) :
    let a := BeaconInner.rounds (RouteCount.seed p w) i
    ¬On a ∧ pi a ≠ none := by
  have b : Shielded (BeaconInner.rounds (RouteCount.seed p w) i) := by
    induction i with
    | zero => exact initial g w
    | succ i ih => exact (advance ih).2.2
  exact ⟨(advance b).1,(advance b).2.1⟩

theorem endless {p : Tree} (g : Busy p) (w : List Bool) :
    ∃ f : Nat → Tree, f 0 = RouteCount.seed p w ∧
      ∀ i, Step (f i) (f (i+1)) ∧ ¬On (f i) := by
  have next (a : {t // Shielded t}) : ∃ b : {t // Shielded t}, Step a.val b.val := by
    rcases a with ⟨_,x,y,d,rfl,h⟩
    obtain ⟨u,k,z⟩ := nextBusy h
    exact ⟨⟨_,x,y,u,rfl,z⟩,.right _ k⟩
  let f : Nat → {t // Shielded t} := Nat.rec ⟨_,initial g w⟩ (fun _ z => Classical.choose (next z))
  exact ⟨fun i => (f i).val,rfl,fun i =>
    ⟨Classical.choose_spec (next (f i)),(advance (f i).property).1⟩⟩

def table : List Tree → Tree
 | [] => app J flag
 | r::rs => app r (app T (table rs))
theorem liveTable (rs : List Tree) : Busy (table rs) := by
  induction rs with
  | nil => exact .l (.core (.nil _))
  | cons _ _ ih => exact .r (.r ih)
#print axioms liveTable
#print axioms misses
#print axioms endless
end RouteAvoid
