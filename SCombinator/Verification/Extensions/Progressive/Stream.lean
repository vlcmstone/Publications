import Std
namespace StreamCheck
def returned (h y root : Bool) : Bool :=
  let k := (h ^^ true) ^^ y
  let u := true ^^ k
  let rho := (true ^^ root) ^^ u
  let a := (true ^^ y) ^^ rho
  true ^^ a

theorem polarity (h y : Bool) : (! (returned h y false)) = h := by
  cases h <;> cases y <;> decide

inductive Tree where
  | s
  | atom (p : Bool)
  | ap (x y : Tree)
open Tree
def parity : Tree → Bool
  | s => true
  | atom b => b
  | ap x y => parity x ^^ parity y

def step : Tree → List Tree → Option (Bool × Tree × List Tree)
  | ap x y, q => step x (y::q)
  | s, f::g::z::q => some (!parity z, f, z::ap g z::q)
  | _, _ => none

def trace : Nat → Tree → List Tree → List Bool
  | 0, _, _ => []
  | n+1, x, q => match step x q with
    | none => []
    | some (b,y,t) => b::trace n y t

def probe := [false,false,true,true,false,true,true,true,true,true].foldr
  (fun b k => if b then ap (ap s (ap s k)) (ap (ap s s) s)
              else ap (ap s k) (ap s s)) (ap (ap s (ap (ap s s) s)) (ap s s))
def sig : List Bool := [true,true,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false]
theorem signatures (b : Bool) :
    trace 17 probe [atom b] = (if b then sig.map Bool.not else sig) := by
  cases b <;> decide

def stuff : List Bool → List Bool
  | [] => []
  | a::r => true::a::stuff r
def unpack : List Bool → List Bool
  | _::a::r => a::unpack r
  | _ => []
theorem unstuff (x : List Bool) : unpack (stuff x) = x := by
  induction x with
  | nil => rfl
  | cons a xs ih => simp [stuff,unpack,ih]

def trailing : List Bool → Nat
  | false::r => trailing r + 1
  | _ => 0
def address (x : List Bool) (n : Nat) :=
  stuff x ++ (true :: List.replicate n false)
theorem suffixLen (x : List Bool) (n : Nat) :
    trailing (address x n).reverse = n := by
  simp only [address, List.reverse_append,List.reverse_cons,List.reverse_replicate,List.append_assoc]
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ,List.cons_append,trailing] using congrArg Nat.succ ih
theorem injective (x y : List Bool) (n m : Nat) (h : address x n = address y m) :
    x = y ∧ n = m := by
  have hn := congrArg (fun z : List Bool => trailing z.reverse) h
  change trailing (address x n).reverse = trailing (address y m).reverse at hn
  rw [suffixLen,suffixLen] at hn
  subst m
  have e : stuff x = stuff y := List.append_cancel_right h
  exact ⟨by simpa only [unstuff] using congrArg unpack e, rfl⟩

def safe : List Bool → Bool
  | false::false::_ => false
  | _::r => safe r
  | [] => true
theorem noPairs (x : List Bool) : safe (stuff x ++ [true]) = true := by
  induction x with
  | nil => rfl
  | cons a xs ih =>
    cases a <;> cases xs <;> simp [stuff,safe] at * <;> assumption

theorem cofinal (d : Nat → Nat) (step' : ∀ i, d i < d (i+1)) (n : Nat) :
    n ≤ d n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.lt_of_le_of_lt ih (step' i)

theorem productive (d : Nat → Nat) (src obs : Nat → Nat)
    (step' : ∀ i, d i < d (i+1)) (mono : ∀ i j, i ≤ j → obs i ≤ obs j)
    (cut : ∀ i, obs (d i) = src i) :
    (∀ n, ∃ t, n ≤ obs t) ↔ (∀ n, ∃ i, n ≤ src i) := by
  constructor
  · intro h n
    obtain ⟨t, ht⟩ := h n
    exact ⟨t, by rw [← cut]; exact Nat.le_trans ht (mono _ _ (cofinal d step' t))⟩
  · intro h n
    obtain ⟨i, hi⟩ := h n
    exact ⟨d i, by rw [cut]; exact hi⟩
#print axioms polarity
#print axioms signatures
#print axioms injective
#print axioms noPairs
#print axioms productive
-- Transcribed finite projections, independent of the abstract productivity theorem.
abbrev Row := Nat × Nat × Nat × Bool
def rows : List Row := [(64,0,1,false),
(66,0,0,false),
(67,0,0,false),
(51,1,1,false),
(52,1,1,false),
(11,2,2,false),
(12,2,3,false),
(13,3,4,false),
(14,4,4,false),
(15,4,5,false),
(20,5,6,false),
(21,5,2,false),
(28,6,5,false),
(29,6,5,false),
(10,2,7,false),
(17,7,7,false),
(18,7,8,false),
(6,9,10,false),
(7,9,10,false),
(8,10,2,true),
(30,8,11,false),
(31,8,12,false),
(32,13,14,false),
(62,15,16,false),
(33,13,14,false),
(63,15,16,false),
(35,11,13,false),
(36,11,15,false),
(37,14,17,true),
(38,14,18,false),
(39,16,17,true),
(40,16,18,false),
(43,17,18,false),
(44,17,18,false),
(42,17,18,false),
(45,18,19,false),
(46,18,1,false),
(47,19,18,true),
(48,19,18,false),
(50,1,9,false),
(53,12,20,false),
(54,12,21,false),
(55,21,22,false),
(57,21,20,true),
(58,22,12,true),
(60,22,12,true)]
def pulse (r : Row) : Bool := r.2.2.2 && r.1 < 56
def spacing : Bool := rows.all fun a => !pulse a || rows.all fun b =>
  a.2.2.1 != b.2.1 || rows.all fun c => b.2.2.1 != c.2.1 || !pulse c ||
    (a.1 == 47 && b.1 == 45 && c.1 == 47)
theorem finiteSpacing : spacing = true := by decide
theorem oddRows : (rows.filter (fun r => r.2.2.2)).map Prod.fst =
    [8,37,39,47,57,58,60] := by decide
def observations : List (Nat × Bool × Bool × Bool × Bool × Bool) :=
 [(6,true,false,false,false,false),
(6,true,false,false,false,false),
(7,true,false,false,false,false),
(7,true,false,false,false,false),
(8,false,true,true,true,true),
(8,false,true,true,true,true),
(10,true,false,false,false,true),
(10,true,false,false,false,true),
(11,true,false,false,true,true),
(11,true,false,false,true,true),
(12,true,false,false,false,true),
(12,true,false,false,false,true),
(13,true,false,false,false,false),
(13,true,false,false,false,false),
(14,true,false,false,false,false),
(14,true,false,false,false,false),
(15,true,false,true,false,false),
(15,true,false,true,false,false),
(17,true,false,false,false,false),
(17,true,false,false,false,false),
(18,true,false,false,false,false),
(18,true,false,false,false,false),
(20,true,true,false,false,true),
(20,true,true,false,false,true),
(21,true,false,false,true,true),
(21,true,false,false,true,true),
(28,true,true,false,false,true),
(28,true,true,false,false,true),
(29,true,true,false,true,false),
(29,true,true,false,true,false),
(30,true,false,false,false,false),
(30,true,false,false,false,false),
(31,true,false,false,true,true),
(31,true,false,false,true,true),
(32,true,true,false,true,false),
(32,true,true,false,true,false),
(33,true,true,true,true,true),
(33,true,true,true,true,true),
(35,true,true,true,false,true),
(35,true,true,true,false,true),
(36,true,true,false,true,false),
(36,true,true,false,true,false),
(37,false,false,false,true,false),
(37,false,false,false,true,false),
(38,true,false,true,true,false),
(38,true,false,true,true,false),
(39,false,false,false,false,false),
(39,false,false,false,false,false),
(40,true,false,true,false,true),
(40,true,false,true,false,true),
(42,true,false,true,true,false),
(42,true,false,true,true,false),
(43,true,false,false,false,false),
(43,true,false,false,false,false),
(44,true,false,true,false,false),
(44,true,false,true,false,false),
(45,true,false,true,false,true),
(45,true,false,true,false,true),
(46,true,false,false,false,false),
(46,true,false,false,false,false),
(47,false,false,false,false,true),
(47,false,false,false,false,true),
(48,true,false,true,true,true),
(48,true,false,true,true,true),
(50,true,false,false,false,false),
(50,true,false,false,false,false),
(51,true,false,false,false,false),
(51,true,false,false,false,false),
(52,true,false,false,true,false),
(52,true,false,false,true,false),
(53,true,false,true,false,false),
(53,true,false,true,false,false),
(54,true,false,false,false,false),
(54,true,false,false,false,false),
(55,true,false,true,true,true),
(55,true,false,true,true,true),
(57,false,true,true,true,true),
(57,false,true,true,true,true),
(58,false,true,true,false,true),
(58,false,true,true,false,true),
(60,false,true,true,false,true),
(60,false,true,true,false,true),
(62,true,true,false,true,false),
(62,true,true,false,true,false),
(63,true,true,true,true,false),
(63,true,true,true,true,false),
(64,true,false,true,false,true),
(64,true,false,true,false,true),
(66,true,false,false,true,true),
(66,true,false,false,true,true),
(67,true,false,false,false,false),
(67,true,false,false,false,false)]
def checkWindow : Bool := observations.all fun (t,a,b,c,d,e) =>
  (if a && b && c && d then (if e then 33 else 63) else 0) ==
  (if t == 33 || t == 63 then t else 0)
theorem finiteWindow : checkWindow = true := by decide
#print axioms finiteSpacing
#print axioms oddRows
#print axioms finiteWindow
-- Macro semantics of a single frontier write on the explicit lists.
namespace Guard
abbrev Tape := List Bool
inductive Phase where
  | start | walk | emit | revisit | reset | back | done
open Phase
inductive Run (b : Bool) : Phase → Tape → Tape → Tape → Tape → Tape → Prop where
  | finish (l r) : Run b done l r l r []
  | startR {l r u v w} : Run b walk (true::l) r u v w →
      Run b start l (true::r) u v w
  | walkR {l r u v w} : Run b walk (false::l) r u v w →
      Run b walk l (false::r) u v w
  | erase {l u v w} : Run b emit (false::l) [] u v w →
      Run b walk l [true] u v w
  | send {l u v w} : Run b revisit l [false,b] u v w →
      Run b emit (false::l) [] u v (b::w)
  | again {l u v w} : Run b reset (false::l) [b] u v w →
      Run b revisit l [false,b] u v w
  | setMark {l u v w} : Run b back l [false,true] u v w →
      Run b reset (false::l) [b] u v w
  | left {l r a u v w} : Run b back l (a::false::r) u v w →
      Run b back (a::l) (false::r) u v w
  | arrive {l r u v w} : Run b done l (true::r) u v w →
      Run b back l (true::r) u v w

def zeros (n : Nat) (r : Tape) := List.replicate n false ++ r
theorem more (n : Nat) (r : Tape) : zeros (n+1) r = zeros n (false::r) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons false) ih
theorem home (b : Bool) (n : Nat) (l r : Tape) :
    Run b back (zeros n (true::l)) (false::r) l (true::zeros (n+1) r) [] := by
  induction n generalizing r with
  | zero => exact .left (.arrive (.finish _ _))
  | succ n ih =>
    have eq : zeros (n+2) r = zeros (n+1) (false::r) := by
      exact more (n+1) r
    rw [eq]
    exact .left (ih (false::r))

theorem outward (b : Bool) (n m : Nat) (l : Tape) :
    Run b walk (zeros m (true::l)) (zeros n [true]) l
      (true :: zeros (m+n+1) [true]) [b] := by
  induction n generalizing m with
  | zero => exact .erase (.send (.again (.setMark (home b m l [true]))))
  | succ n ih =>
    rw [show m + (n+1) + 1 = (m+1)+n+1 by omega]
    exact .walkR (ih (m+1))
theorem oneBit (b : Bool) (n : Nat) (l : Tape) :
    Run b start l (true::zeros n [true]) l (true::zeros (n+1) [true]) [b] := by
  apply Run.startR
  simpa only [Nat.zero_add,zeros,List.replicate_zero,List.nil_append] using outward b n 0 l
#print axioms oneBit
end Guard
end StreamCheck