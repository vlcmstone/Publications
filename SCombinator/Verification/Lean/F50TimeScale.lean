import F50TimedRoot
import F50SourceClock

/- The same physical trajectory carries three clocks. The least
   missing source instruction, the list of successful rows and
   the first signalled state have different indices. -/
namespace Fixed50.TimeScale
open Bare Relay Physical
open Nat.Partrec (Code)
open Growth (leaves)
open Fixed50.Result (tree)
open Fixed50.Index (interpreter frame)
open Fixed50.Observable (state Event bits)
open Fixed50.EndCost (signal)
open Fixed50.Surcharge (ones)
open Fixed50.Quadratic (charge reserve)
open Fixed50.Price (gain Journey)
noncomputable section
set_option maxHeartbeats 2150000
set_option maxRecDepth 8192
variable {n : Nat} {q : Fin n} {T : Tape.TM n} {f : Word →. Word}
  {a : Tree} {x y : Word} {k j : Nat}

def turns (k : Nat) (y : Word) := 2*(k+1)+13*(y.length+2)
def price (p x : Word) (k : Nat) (y : Word) :=
  let z := Standard.input x
  Quadratic.fixed p z + charge (reserve p z) (turns k y)

theorem threshold (c : Main.PhysicalLaw a) (e : Event a y j) (i : Nat) :
    signal a i ↔ j ≤ i := by
  have t := Observable.trajectory c i
  constructor
  · rintro ⟨v,u,d⟩
    have r : v = state a i := u.elim (fun h => Option.some.inj (h.symm.trans t.1))
      (fun h => Option.some.inj (h.symm.trans t.2.1))
    subst v
    exact Nat.le_of_not_gt (fun z => (Observable.absent _).mp (e.1 i z).1 d)
  · intro l
    exact ⟨_,Or.inl t.1,((Observable.readAt _ _).mp (e.2.1 i l).1).1⟩

structure Stamp (q : Fin n) (T : Tape.TM n) (x y : Word) (k j : Nat) : Prop where
  stop : SourceClock.First T (Contract.input q (Standard.input x)) k (LinearBridge.literal y)
  validation : Event (tree (file q (Blocks.twin T)) x) y j
  visible : ∀ i, signal (tree (file q (Blocks.twin T)) x) i ↔ j ≤ i
  actions :
    let p := file q (Blocks.twin T)
    let z := Standard.input x
    ∃ (js : List Nat) (u : Rows.State),
      Journey (scan p z) js (.run u) ∧ u.pc = Rows.Pc.stop ∧ u.out = LinearBridge.literal y ∧
      turns k y ≤ js.length ∧ 79*js.length ≤ gain js ∧
      Quadratic.fixed p z + charge (reserve p z) js.length ≤ j
  cost :
    let p := file q (Blocks.twin T)
    let a := tree p x
    price p x k y ≤ j ∧
      TimedRoot.mass p x + 2*price p x k y ≤ leaves (state a j) + ones (bits a j)

theorem stamp (s : WordRoot.Program q T f) (h : y ∈ f x) : ∃ k j, Stamp q T x y k j := by
  let p := file q (Blocks.twin T)
  let a := tree p x
  let z := Standard.input x
  have c := (s.decoded x).active
  obtain ⟨j,e,_⟩ := (s.decoded x).success y h
  have l := threshold c e
  have r := (s.source x (LinearBridge.literal y)).mpr ⟨y,h,rfl⟩
  obtain ⟨k,js,u,d,g,b,w,v,m,t⟩ := SourceClock.cost q (Blocks.twin T)
    (z:=z) (w:=LinearBridge.literal y) r ((l j).mpr (Nat.le_refl j))
  rw [← LinearBridge.substitution,LinearBridge.linear] at v
  have bnd : price p x k y ≤ j :=
    Nat.le_trans (Nat.add_le_add_left (Quadratic.mono (reserve p z) v) _) t
  refine ⟨k,j,d,e,l,⟨js,u,g,b,w,v,m,t⟩,bnd,?_⟩
  have z₀ : leaves a = TimedRoot.mass p x := LeafBound.atSeed _
  change TimedRoot.mass p x + 2*price p x k y ≤ leaves (state a j) + ones (bits a j)
  rw [← z₀]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 bnd) _)
    (LeafBound.validation c e).1

theorem unique {v : Word} {i l : Nat} (a : Stamp q T x y k j) (b : Stamp q T x v l i) :
    k=l ∧ j=i ∧ y=v := by
  have t := (SourceClock.unique a.stop b.stop).1
  have r : j=i := le_antisymm ((a.visible i).mp ((b.visible i).mpr (Nat.le_refl _)))
    ((b.visible j).mp ((a.visible j).mpr (Nat.le_refl _)))
  subst i
  have u := (a.validation.2.1 j (Nat.le_refl _)).1
  have v₁ := (b.validation.2.1 j (Nat.le_refl _)).1
  exact ⟨t,rfl,Option.some.inj (u.symm.trans v₁)⟩

def AtInput (q : Fin n) (T : Tape.TM n) (x : Word) (r : Part Word) :=
  TimedRoot.Run (file q (Blocks.twin T)) x r ∧
  ∀ y, y ∈ r ↔ ∃ k j, Stamp q T x y k j

theorem input (s : WordRoot.Program q T f) (x : Word) : AtInput q T x (f x) := by
  refine ⟨TimedRoot.run s x,fun y => ⟨stamp s,?_⟩⟩
  rintro ⟨_,j,h⟩
  exact ((s.decoded x).unrestricted y).mpr
    ⟨_,Free.path (Observable.trajectory (s.decoded x).active j).1,
      (h.validation.2.1 j (Nat.le_refl _)).1⟩

theorem fixed :
    ∃ (n : Nat) (T : Tape.TM n) (q : Fin n),
      let p := file q (Blocks.twin T)
      WordRoot.Program q T interpreter ∧ Primrec₂ (fun c x => Syntax.code (tree p (frame c x))) ∧
      ∀ f : Word →. Word, Partrec f ↔ ∃ c : Code, ∀ x, AtInput q T (frame c x) (f x) := by
  obtain ⟨n,T,q,s,g,r⟩ := TimedRoot.fixed
  refine ⟨n,T,q,s,g,?_⟩
  intro f
  constructor
  · intro h
    obtain ⟨c,e⟩ := (Index.allPrograms f).mp h
    refine ⟨c,fun x => ?_⟩
    rw [← e x]
    exact input s (frame c x)
  · rintro ⟨c,h⟩
    exact (r f).mpr ⟨c,fun x => (h x).1⟩
end

#print axioms Fixed50.TimeScale.threshold
#print axioms Fixed50.TimeScale.stamp
#print axioms Fixed50.TimeScale.unique
#print axioms Fixed50.TimeScale.input
#print axioms Fixed50.TimeScale.fixed
end Fixed50.TimeScale
