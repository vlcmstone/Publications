import F50Online

/- Closed public statement, with actual output words rather than their
   tape literals. One fixed transducer reads bits of leaf increments. -/
namespace Fixed50.Observable
open Bare Relay Physical Free
open Beacon (On detect)
open Growth (leaves)
open Relay.Parity (encoded)
open Relay.JointGraph (Both)
open LinearBridge (literal)
open Fixed50.Result (tree)
open Fixed50.Main (transduce)
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 12288

variable {a t u v : Tree} {i j : Nat} {f : Word →. Word} {x y w p : Word}

def Never (a : Tree) :=
  (∀ t, Path a t → read t=none ∧ ¬BareEvent.flat t) ∧
  ∀ i, leaves (state a i) < leaves (state a (i+1)) ∧
    3 ∉ run initial (bits a i) ∧ decodeBits (bits a i)=none

theorem endless (h : Both a (encoded f x)) (g : Assembly.exactTime f x a)
    (d : ¬∃ y, y ∈ f x) : Never a := by
  obtain ⟨silence,noFlat⟩ := g.2 d
  have r := Main.physical h
  refine ⟨fun _ q => ⟨(absent _).mpr (noFlat _ q).1,(noFlat _ q).2⟩,?_⟩
  intro i
  have t := trajectory r i
  have less := Delta.monotone (headStep t.2.2.1)
  have different := mt t.2.2.2.2.2.mpr (noFlat _ (Free.path t.1)).2
  exact ⟨by omega,by rw [inputOnly r];exact silence i,unsealed r (silence i)⟩

theorem agree (h : Both a (encoded f x)) (g : Assembly.exactTime f x a) (i : Nat) :
    read (state a i)=decodeBits (bits a i) := by
  by_cases d : ∃ y, y ∈ f x
  · obtain ⟨y,d⟩ := d
    obtain ⟨j,u⟩ := aligned h g d
    rcases Nat.lt_or_ge i j with v|v
    · exact (u.1 i v).1.trans (u.1 i v).2.1.symm
    · exact (u.2.1 i v).1.trans (u.2.1 i v).2.1.symm
  · have u := endless h g d
    exact (u.1 _ (Free.path (trajectory (Main.physical h) i).1)).1.trans (u.2 i).2.2.symm

def StreamGraph (a : Tree) (r : Word → Prop) :=
  ∀ y, r y ↔ ∃ k, run initial (bits a k)=Character.output y

structure Computes (a : Tree) (f : Word →. Word) (x : Word) : Prop where
  active : Main.PhysicalLaw a
  decoded : ∀ y, y ∈ f x ↔ ∃ i t, orbit a i=some t ∧ LeftmostH.iter a i=some t ∧ read t=some y
  unrestricted : ∀ y, y ∈ f x ↔ ∃ t, Path a t ∧ read t=some y
  persistent : ∀ t y, Path a t → read t=some y → ∀ u, Path t u → read u=some y
  finiteState : StreamGraph a (fun y => y ∈ f x)
  agreement : ∀ i, read (state a i)=decodeBits (bits a i)
  success : ∀ y, y ∈ f x → ∃ j, Event a y j ∧
    ∃ k, j=k+1 ∧ run initial (bits a k)=y.map Schedule.digit ∧
      emit (finish initial (bits a k)) (bitAt a k)=[3]
  divergence : (¬∃ y, y ∈ f x) → Never a

theorem output (h : Both a (encoded f x)) (c : Numeric.sync a (encoded f x))
    (g : Assembly.exactTime f x a) : Computes a f x := by
  refine ⟨Main.physical h,directGraph h,freeGraph h,
    fun _ _ q e _ r => (persisted h q e r).1,?_,agree h g,?_,endless h g⟩
  · intro y
    simp only [inputOnly (Main.physical h)]
    exact Stream.decoded c y
  · intro y d
    obtain ⟨j,e⟩ := aligned h g d
    exact ⟨j,e,sealStep e⟩

theorem reverse (h : ∀ x, Main.PhysicalLaw (tree p x))
    (g : ∀ x, StreamGraph (tree p x) (fun y => y ∈ f x)) : Partrec f := by
  apply Main.reverse (p:=p)
  intro x y
  simp only [parities (h x),← online]
  exact g x y

theorem growth_only (f : Word →. Word) :
    Partrec f ↔ ∃ p, ∀ x, Main.PhysicalLaw (tree p x) ∧
      StreamGraph (tree p x) (fun y => y ∈ f x) := by
  constructor
  · intro g
    obtain ⟨n,T,q,s⟩ := Main.forward g
    refine ⟨file q (Blocks.twin T),fun x => ?_⟩
    obtain ⟨a,b,t,h⟩ := s.2 x
    exact ⟨h,(output a b t).finiteState⟩
  · rintro ⟨_,j⟩
    exact reverse (fun x => (j x).1) (fun x => (j x).2)

def Statement (f : Word →. Word) :=
  ∃ (n : Nat) (T : Tape.TM n) (q : Fin n),
    let p := file q (Blocks.twin T)
    ∀ x,
      let a := tree p x
      a=outer ((channel p (Standard.input x)).foldr bit Z) ∧
      SizeH.nodes a=1315677+1296*p.length+16848*(x.length+2) ∧
      height a=4347+60*p.length+780*(x.length+2) ∧ Computes a f x

theorem universal (f : Word →. Word) : Partrec f ↔ Statement f := by
  constructor
  · intro g
    obtain ⟨n,T,q,s⟩ := Main.forward g
    refine ⟨n,T,q,?_⟩
    intro p x
    obtain ⟨a,b,t,_⟩ := s.2 x
    exact ⟨Physical.fold _,(physicalSize p x).1,(physicalSize p x).2,output a b t⟩
  · rintro ⟨n,T,q,s⟩
    let p := file q (Blocks.twin T)
    have g (x) : Computes (tree p x) f x := (s x).2.2.2
    exact reverse (p:=p) (fun x => (g x).active) (fun x => (g x).finiteState)

end

#print axioms Fixed50.Observable.endless
#print axioms Fixed50.Observable.agree
#print axioms Fixed50.Observable.output
#print axioms Fixed50.Observable.reverse
#print axioms Fixed50.Observable.growth_only
#print axioms Fixed50.Observable.universal
end Fixed50.Observable
