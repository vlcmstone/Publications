import F50Coverage
import F50Result
import RelayAssembly

/- One word p for all inputs, one seed for all views. The small reader
   and the literal filter are constants, outside every quantifier. -/
namespace Fixed50.Main
open Bare Relay Physical
open Relay.JointGraph (Both)
open Relay.Parity (encoded)
open Relay.Numeric (sync)
open Result (tree)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12288

def transduce (bits : Word) : List Nat :=
  Stream.strip 0 (Pace.pay (Capacity.scan Capacity.sizes.1 ⟨1,by decide⟩ bits))
def byBits (p : Word) (f : Word →. Word) :=
  ∀ x y, y ∈ f x ↔ ∃ n, transduce (Witness.sample (tree p x) n) = Character.output y

theorem length {x t : Tree} {i : Nat} (e : orbit x i = some t) :
    (Witness.sample x i).length = i := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    cases h : H x with
    | none =>
      have stuck (j : Nat) : orbit x (j+1) = none := by
        induction j with
        | zero => exact h
        | succ k hk => rw [orbit,hk]; rfl
      rw [stuck] at e
      contradiction
    | some u =>
      rw [Free.shift h] at e
      rw [Witness.sample,h]
      exact congrArg Nat.succ (ih e)

def PhysicalLaw (a : Tree) :=
  ∀ i, ∃ t u, orbit a i = some t ∧ LeftmostH.iter a i = some t ∧
    H t = some u ∧ LeftmostH.L t = some u ∧
    Growth.leaves u - Growth.leaves t = Growth.leaves (Growth.third t) - 1 ∧
    (Witness.sample a i).length = i ∧
    (BareEvent.flat t ↔ Growth.leaves u = Growth.leaves t)

theorem physical {a : Tree} {R : Word → Prop} (h : Both a R) : PhysicalLaw a := by
  intro i
  obtain ⟨t,u,f,g,k,b,l⟩ := Total.evolve h i
  exact ⟨t,u,f,g,k,b,l,length f,Total.flat k⟩

def same (p : Word) (f : Word →. Word) :=
  byBits p f ∧ ∀ x,
    let a := tree p x
    Both a (encoded f x) ∧ sync a (encoded f x) ∧ Assembly.exactTime f x a ∧ PhysicalLaw a

def Realizes (f : Word →. Word) :=
  ∃ (n : Nat) (T : Tape.TM n) (q : Fin n), same (file q (Blocks.twin T)) f

theorem together {n : Nat} (T : Tape.TM n) (q : Fin n) (z : Word)
    {R : Word → Prop} (d : ∀ w, LogProof.Result T (Contract.input q z) w ↔ R w) :
    Both (atInput q (Blocks.twin T) z) R ∧ sync (atInput q (Blocks.twin T) z) R :=
  ⟨Result.tape q (Blocks.twin T) z d,Coverage.tape Result.verified T q z d⟩

theorem forward {f : Word →. Word} (h : Partrec f) : Realizes f := by
  obtain ⟨n,q,M,g⟩ := LinearBridge.linearPost h
  let T := PostBridge.compile M
  let a := PostBridge.base q
  let p := file a (Blocks.twin T)
  have both (x : Word) : Both (tree p x) (encoded f x) ∧ sync (tree p x) (encoded f x) :=
    together T a (Standard.input x) (R:=encoded f x)
      (fun w => (Input.bridge M q (LinearBridge.literal x) w).symm.trans (g x w))
  refine ⟨n+n,T,a,fun x => Stream.decoded (both x).2,fun x => ?_⟩
  obtain ⟨b,t⟩ := both x
  exact ⟨b,t,Assembly.timing f x _ b t,physical b⟩

theorem reverse {f : Word →. Word} {p : Word} (law : byBits p f) : Partrec f :=
  Character.converse (tree p) (Result.prim p).to_comp law

theorem criterion (f : Word →. Word) : Partrec f ↔ Realizes f := by
  refine ⟨forward,?_⟩
  rintro ⟨_,_,_,g,_⟩
  exact reverse g

theorem parityOnly (f : Word →. Word) : Partrec f ↔ ∃ p, byBits p f := by
  constructor
  · intro h
    obtain ⟨n,T,q,b,_⟩ := forward h
    exact ⟨file q (Blocks.twin T),b⟩
  · rintro ⟨_,g⟩
    exact reverse g

end
#print axioms Fixed50.Main.length
#print axioms Fixed50.Main.physical
#print axioms Fixed50.Main.together
#print axioms Fixed50.Main.forward
#print axioms Fixed50.Main.reverse
#print axioms Fixed50.Main.criterion
#print axioms Fixed50.Main.parityOnly
end Fixed50.Main
