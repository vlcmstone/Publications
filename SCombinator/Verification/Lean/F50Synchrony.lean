import F50Output

/- The measurable stream is computed from a list of leaf counts.
   There is no initial absolute bit. The fallback leaf in state is
   unreachable when PhysicalLaw holds. -/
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

def state (a : Tree) (i : Nat) := (orbit a i).getD Bare.Tree.S
def bitAt (a : Tree) (i : Nat) :=
  decide ((leaves (state a (i+1)) - leaves (state a i)) % 2 = 1)
def bits (a : Tree) (k : Nat) : Word := (List.range k).map (bitAt a)

theorem atTime (e : orbit a i=some t) : state a i=t := by simp [state,e]
theorem prefixStep (q : orbit a i=some t) (h : H t=some u) :
    Witness.sample a (i+1)=Witness.sample a i ++ [Delta.inc t u] := by
  induction i generalizing a with
  | zero =>
    change some a=some t at q
    cases q
    simp [Witness.sample,h]
  | succ i ih =>
    cases g : H a with
    | none =>
      have stuck (j : Nat) : orbit a (j+1)=none := by
        induction j with
        | zero => exact g
        | succ k hk => rw [orbit,hk];rfl
      rw [stuck] at q
      contradiction
    | some b =>
      rw [Free.shift g] at q
      have unroll (k : Nat) : Witness.sample a (k+1) =
          Delta.inc a b :: Witness.sample b k := by rw [Witness.sample,g]
      rw [unroll,unroll,ih q,List.cons_append]

theorem parities (h : Main.PhysicalLaw a) (i : Nat) :
    Witness.sample a i=bits a i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨t,u,q,_,e,_⟩ := h i
    have r : orbit a (i+1)=some u := by rw [orbit,q];exact e
    have v : bitAt a i=Delta.inc t u := by rw [bitAt,atTime q,atTime r]; rfl
    rw [prefixStep q e,ih]
    simp only [bits,List.range_succ,List.map_append,List.map_singleton,v]

theorem trajectory (h : Main.PhysicalLaw a) (i : Nat) :
    orbit a i=some (state a i) ∧ LeftmostH.iter a i=some (state a i) ∧
    H (state a i)=some (state a (i+1)) ∧ LeftmostH.L (state a i)=some (state a (i+1)) ∧
    leaves (state a (i+1))-leaves (state a i)=leaves (Growth.third (state a i))-1 ∧
    (BareEvent.flat (state a i) ↔ leaves (state a (i+1))=leaves (state a i)) := by
  obtain ⟨t,u,q,l,e,b,d,_,z⟩ := h i
  have r : orbit a (i+1)=some u := by rw [orbit,q];exact e
  rw [atTime q,atTime r]
  exact ⟨q,l,e,b,d,z⟩

theorem unsealed (h : Main.PhysicalLaw a) (d : 3 ∉ Stream.read a i) :
    decodeBits (bits a i)=none := by
  rw [← parities h]
  exact silent d
theorem decodes (h : Main.PhysicalLaw a) (d : Stream.read a i=Character.output y) :
    decodeBits (bits a i)=some y := by
  rw [← parities h,sealed]
  exact d

def Event (a : Tree) (y : Word) (j : Nat) :=
  (∀ i, i<j → read (state a i)=none ∧ decodeBits (bits a i)=none ∧
    3 ∉ transduce (bits a i)) ∧
  (∀ i, j≤i → read (state a i)=some y ∧ decodeBits (bits a i)=some y ∧
    transduce (bits a i)=Character.output y) ∧
  (∀ i, leaves (state a (i+1))=leaves (state a i) ↔ i=j) ∧
  (∀ v, Path (state a j) v → read v=some y) ∧
  (∀ v, Path (state a (j+1)) v → ¬BareEvent.flat v)

theorem aligned (h : Both a (encoded f x)) (g : Assembly.exactTime f x a)
    (d : y ∈ f x) : ∃ j, Event a y j := by
  have r := Main.physical h
  obtain ⟨j,t,e,l,f₀,o,q,off,on,_⟩ := g.1 y d
  obtain ⟨k,v,q₀,_,_,_,_,before,only⟩ :=
    (BinaryLift.first h.1 (literal y)).2.2.mp ⟨y,d,rfl⟩
  obtain ⟨ik,eq⟩ := only j t (.inl e) f₀
  subst j t
  have ans : read v=some y := (readAt _ _).mpr ⟨o,by rw [q,Standard.recoverWord]⟩
  refine ⟨k,?_,?_,?_,?_,?_⟩
  · intro i p
    have u := trajectory r i
    refine ⟨(absent _).mpr (before _ p _ (.inl u.1)),unsealed r (off _ p),?_⟩
    rw [← parities r]
    exact off _ p
  · intro i p
    refine ⟨?_,decodes r (on _ p),?_⟩
    · rcases Nat.eq_or_lt_of_le p with b|b
      · subst i;rw [atTime q₀];exact ans
      · obtain ⟨_,m,w⟩ := Once.later q₀ b (trajectory r i).1
        exact (persisted h (Free.path q₀) ans (.more (headStep m) w)).1
    · rw [← parities r]
      exact on _ p
  · intro i
    obtain ⟨w,_,_,_,_,m⟩ := trajectory r i
    rw [← m]
    constructor
    · exact fun a => (only i _ (.inl w) a).1.symm
    · rintro rfl
      rw [atTime q₀]
      exact f₀
  · intro a t
    rw [atTime q₀] at t
    exact (persisted h (Free.path q₀) ans t).1
  · intro a t
    have b := (trajectory r k).2.2.1
    rw [atTime q₀] at b
    exact (BinaryLift.first h.1 []).2.1 v _ a (Free.path q₀) f₀ b t

end

#print axioms Fixed50.Observable.atTime
#print axioms Fixed50.Observable.prefixStep
#print axioms Fixed50.Observable.parities
#print axioms Fixed50.Observable.trajectory
#print axioms Fixed50.Observable.unsealed
#print axioms Fixed50.Observable.decodes
#print axioms Fixed50.Observable.aligned
end Fixed50.Observable
