import F50Synchrony

/- A synchronous machine. The two components of a state occupy fixed
   finite sets. No growing output buffer is read by a transition. -/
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

abbrev State := Relay.Capacity.State 106 × Fin 39
def initial : State := (⟨1,by decide⟩,0)

def next (q : State) (b : Bool) : State :=
  let v := Product.unit Product.small q.1.val b
  let c := v % 4
  (⟨v/4,Capacity.inside Capacity.sizes.1 q.1.property.1 q.1.property.2 b⟩,
    if c=0 ∨ c=3 then q.2 else Stream.advance q.2)

def emit (q : State) (b : Bool) : List Nat :=
  let c := Product.unit Product.small q.1.val b % 4
  if c=0 then [] else if c=3 ∨ q.2.val=29 then [c] else []

def run : State → Word → List Nat
  | _, [] => []
  | q, b::w => emit q b ++ run (next q b) w

def finish : State → Word → State
  | q, [] => q
  | q, b::w => finish (next q b) w

theorem single (q : State) (b : Bool) :
    (emit q b).length ≤ 1 ∧ ∀ j ∈ emit q b, 1 ≤ j ∧ j ≤ 3 := by
  have v : Product.unit Product.small q.1.val b % 4 < 4 :=
    Nat.mod_lt _ (by decide)
  unfold emit
  dsimp only
  split
  · simp
  split
  · simp; omega
  · simp

theorem append (q : State) (x y : Word) :
    run q (x++y) = run q x ++ run (finish q x) y := by
  induction x generalizing q with
  | nil => simp [run,finish]
  | cons b x ih =>
    simp only [List.cons_append,run,ih,finish,List.append_assoc]

theorem bounded (q : State) (x : Word) : (run q x).length ≤ x.length := by
  induction x generalizing q with
  | nil => exact Nat.le_refl _
  | cons b x ih =>
    have u := ih (next q b)
    have v := (single q b).1
    rw [run,List.length_append,List.length_cons]
    omega

theorem composes (q : State) (x : Word) :
    run q x=Stream.strip q.2 (Pace.pay (Capacity.scan Capacity.sizes.1 q.1 x)) := by
  induction x generalizing q with
  | nil => rfl
  | cons b x ih =>
    rw [run,ih,Capacity.scan]
    let c := Product.unit Product.small q.1.val b % 4
    by_cases f : c=0
    · unfold c at f
      simp [emit,next,Pace.pay,f]
    · have off : (Product.unit Product.small q.1.val b % 4 != 0)=true :=
        bne_iff_ne.mpr f
      by_cases endBit : c=3
      · unfold c at endBit f
        simp [emit,next,Pace.pay,Stream.strip,endBit]
      · unfold c at endBit f
        by_cases k : q.2.val=29 <;> simp [emit,next,Pace.pay,off,Stream.strip,f,endBit,k]

theorem online (b : Word) : run initial b=transduce b := composes initial b

theorem inputOnly (h : Main.PhysicalLaw a) (i : Nat) :
    run initial (bits a i)=Stream.read a i := by
  rw [online,← parities h]
  rfl

theorem inject (q t : State)
    (e : (q.1.val-1)*39+q.2.val=(t.1.val-1)*39+t.2.val) : q=t := by
  have x := q.1.property
  have y := t.1.property
  have z := q.2.isLt
  have u := t.2.isLt
  exact Prod.ext (Subtype.ext (by omega)) (Fin.ext (by omega))

theorem bound (q : State) : (q.1.val-1)*39+q.2.val < 4134 := by
  have x := q.1.property
  have y := q.2.isLt
  omega

theorem sealStep (h : Event a y j) :
    ∃ k, j=k+1 ∧ run initial (bits a k)=y.map Schedule.digit ∧
      emit (finish initial (bits a k)) (bitAt a k)=[3] := by
  have e := (online _).trans (h.2.1 j (Nat.le_refl _)).2.2
  have m : 3 ∈ run initial (bits a j) := by rw [e,Character.output];simp
  cases j with
  | zero => simp [bits,run] at m
  | succ k =>
    have z : bits a (k+1)=bits a k ++ [bitAt a k] := by
      simp [bits,List.range_succ]
    have off : 3 ∉ run initial (bits a k) := by
      rw [online]
      exact (h.1 k (Nat.lt_succ_self _)).2.2
    rw [z,append,run,run,List.append_nil] at m e
    have d := (List.mem_append.mp m).resolve_left off
    have l := (single (finish initial (bits a k)) (bitAt a k)).1
    refine ⟨k,rfl,?_⟩
    generalize emit (finish initial (bits a k)) (bitAt a k)=w at d l e ⊢
    cases w with
    | nil => cases d
    | cons b w =>
      have u : w=[] := List.eq_nil_of_length_eq_zero (by simpa using l)
      subst w
      have g : 3=b := List.mem_singleton.mp d
      subst b
      exact ⟨List.append_cancel_right e,rfl⟩

end

#print axioms Fixed50.Observable.single
#print axioms Fixed50.Observable.append
#print axioms Fixed50.Observable.bounded
#print axioms Fixed50.Observable.composes
#print axioms Fixed50.Observable.online
#print axioms Fixed50.Observable.inputOnly
#print axioms Fixed50.Observable.inject
#print axioms Fixed50.Observable.bound
#print axioms Fixed50.Observable.sealStep
end Fixed50.Observable
