import F50PulseDebt

/- A second parity observer. Each call consumes a single input bit,
   writes one raw code, and uses no boundary indication. -/
namespace Fixed50.PulseReader
open Relay.Envelope (Walk)
open Fixed50.LiteralMask (mask tag push tokens)
open Fixed50.PulseBank (output Fits initial step splitOutput)
open Fixed50.PulseDebt (scan tick edge cat)
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192

def detect (x y : Nat) (b : Bool) := max (tag true x b) (tag false y b)
def online : Nat → Nat → Nat → List Bool → List Nat
  | _,_,_,[] => []
  | c,x,y,b::w =>
    let k := tick c (detect x y b)
    k.2 :: online k.1 (push true x b) (push false y b) w

def raw := online 0 1 1

theorem finite (p b : Bool) (x : Nat) : push p x b < 2^17 := by
  have n : mask p b < 2^16 := by cases b <;> cases p <;> decide
  have k := Nat.and_lt_two_pow x n
  apply Nat.or_lt_two_pow (by decide : 1 < 2^17)
  rw [Nat.shiftLeft_eq]
  omega

theorem compose (w : List Bool) (c x y : Nat) :
    online c x y w = scan c (output x y w) := by
  induction w generalizing c x y with
  | nil => rfl
  | cons b w ih =>
    have k : output x y (b::w)=
        detect x y b :: output (push true x b) (push false y b) w := rfl
    rw [k,scan,online]
    exact congrArg (List.cons _) (ih _ _ _)

theorem take (w : List Bool) (c x y n : Nat) :
    online c x y (w.take n) = (online c x y w).take n := by
  induction w generalizing c x y n with
  | nil => simp [online]
  | cons b w ih =>
    cases n with
    | zero => rfl
    | succ i =>
      exact congrArg (List.cons (tick c (detect x y b)).2)
        (ih (tick c (detect x y b)).1 (push true x b) (push false y b) i)

theorem quiet (w : List Bool) (x y : Nat) :
    scan 3 (output x y w)=w.map (fun _ => 0) := by
  induction w generalizing x y with
  | nil => rfl
  | cons b w ih =>
    have k : output x y (b::w)=
        detect x y b :: output (push true x b) (push false y b) w := rfl
    rw [k,scan,List.map_cons]
    exact congrArg (List.cons 0) (ih _ _)

variable {s c x y : Nat} {w : List Bool} {o : List Nat}

theorem follows (a : Walk s c w o) (u : s<11) (v : c≤3)
    (e : Fits true s x) (f : Fits false s y) : scan c (output x y w)=o := by
  induction a generalizing x y with
  | nil => rfl
  | done t bs => exact quiet bs _ _
  | @step s c a bs os nc mem _ ih =>
    obtain ⟨j,l,g,z,t⟩ := step u mem e f
    obtain ⟨⟨finish,replay⟩,bound⟩ := edge (c:=c) (by omega) l
    rw [splitOutput,cat,g,finish,replay,ih j bound z t]

theorem agrees (a : Walk 0 0 w o) :
    raw w=o ∧ Relay.Product.read Relay.Product.small 1 w=o := by
  refine ⟨?_,(Relay.Envelope.signals a).1⟩
  rw [raw,compose]
  exact follows a (by decide) (by decide) (initial _) (initial _)

theorem prefixes (a : Walk 0 0 w o) (i : Nat) :
    raw (w.take i)=Relay.Product.read Relay.Product.small 1 (w.take i) := by
  have e : raw (w.take i)=(raw w).take i := take w _ _ _ i
  rw [e,(agrees a).1,(Relay.Envelope.prefixes a i).1]

#print axioms Fixed50.PulseReader.finite
#print axioms Fixed50.PulseReader.compose
#print axioms Fixed50.PulseReader.take
#print axioms Fixed50.PulseReader.quiet
#print axioms Fixed50.PulseReader.follows
#print axioms Fixed50.PulseReader.agrees
#print axioms Fixed50.PulseReader.prefixes
end Fixed50.PulseReader
