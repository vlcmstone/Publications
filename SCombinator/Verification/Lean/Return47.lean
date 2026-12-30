import Counter45
namespace Return47
open Head45 Head45.Term
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
abbrev T := S ⬝ S
def e (x : Term) := S ⬝ (S ⬝ f0 ⬝ x)
def s (x : Term) := S ⬝ t x
def sig (x : Term) := w ⬝ (S ⬝ n0 ⬝ x)
def pack (x : Term) := S ⬝ (S ⬝ x)
def K (h x : Term) := w ⬝ pack h ⬝ s x
def rows (h : Term) := [T,S,w ⬝ pack h]
def call1 := install (d S ⬝ s S) [S ⬝ f0,S]
def special := install pop (rows call1)
def gate (p x : Term) := S ⬝ (s p ⬝ d (K o x))
def frame (p x : Term) := K special (d S ⬝ gate p x)
def Pre (n : Nat) (u a b : Term) := ∀ xs, ∃ ys, run n (spine u xs) = some (spine a (b :: ys))
theorem direct (p x y : Term) : Pre 26 (frame p x ⬝ d y) y (gate p x ⬝ d y) := by
  intro xs
  exact ⟨_,rfl⟩
def result (n : Nat) (u : Term) : Term :=
  match run (n-1) (spine u []) with
  | some (S,ap (ap (ap _ (ap _ r)) _) _::_) => r
  | _ => S
def R (p x y : Term) := result 170 (frame p x ⬝ t y)
theorem pos (p x y : Term) : Pre 170 (frame p x ⬝ t y) p (t (R p x y)) := by
  intro xs
  exact ⟨_,rfl⟩
theorem posD (p x y v : Term) : Pre 8 (R p x y ⬝ d v) x (d v) := by
  intro xs
  exact ⟨_,rfl⟩
def Go (u a b : Term) := ∃ n, Pre n u a b
theorem seq (m n : Nat) (u : Term × List Term) :
    run (m+n) u = (run m u).bind (run n) := by
  induction m generalizing u with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.succ_add]
    rcases u with ⟨h,l⟩
    cases h with
    | atom => simp [run]
    | ap => simp [run]
    | S =>
      match l with
      | [] | [_] | [_,_] => simp [run]
      | f::g::x::xs => exact ih _
theorem Go.thenGo {u a b c z : Term} (h : Go u a b) (k : Go (a ⬝ b) c z) : Go u c z := by
  obtain ⟨m,h⟩ := h
  obtain ⟨n,k⟩ := k
  refine ⟨m+n,fun xs => ?_⟩
  obtain ⟨ys,e1⟩ := h xs
  obtain ⟨zs,e2⟩ := k ys
  exact ⟨zs, by rw [seq,e1]; exact e2⟩
structure Via (y x : Term) : Prop where
  rd : ∀ v, Go (y ⬝ d v) x (d v)
  re : ∀ v, Go (y ⬝ e v) x (e v)
  rs : ∀ v, Go (y ⬝ s v) x (s v)
theorem ident (x : Term) : Via x x :=
  ⟨fun _ => ⟨0,fun xs => ⟨xs,rfl⟩⟩,fun _ => ⟨0,fun xs => ⟨xs,rfl⟩⟩,fun _ => ⟨0,fun xs => ⟨xs,rfl⟩⟩⟩
theorem Via.chain {x y z : Term} (f : Via x y) (g : Via y z) : Via x z :=
  ⟨fun v => (f.rd v).thenGo (g.rd v),fun v => (f.re v).thenGo (g.re v),fun v => (f.rs v).thenGo (g.rs v)⟩
def payload (n : Nat) (u : Term) : Term :=
  match run (n-1) (spine u []) with
  | some (S,ap (ap _ (ap _ r)) _::_) => r
  | _ => S
def lastArg (n : Nat) (u : Term) : Term :=
  match run (n-1) (spine u []) with
  | some (S,_::_::ap _ r::_) => r
  | _ => S
def right (u : Term) := match u with | ap _ r => r | _ => S
def peek := install (S ⬝ n0 ⬝ S) [S ⬝ f0]
def emit := install (S ⬝ n0 ⬝ S) [T]
def stop (b : Term) := cell emit b
def guard (a b : Term) := cell o (plain a (cell o (nextZero b)))
def dec (a b : Term) := cell pop (guard a b)
def test (a b : Term) := cell peek (guard a b)
def inc (a b : Term) := cell (install o (rows emit ++ row o ++ [T,t (S ⬝ a)])) b
def req (a b y : Term) := view (guard a b) (t y)
theorem rVia (p x y : Term) : Via (R p x y) (x) := by
  exact ⟨fun v => ⟨8,fun _xs => ⟨_,rfl⟩⟩, fun v => ⟨7,fun _xs => ⟨_,rfl⟩⟩, fun v => ⟨6,fun _xs => ⟨_,rfl⟩⟩⟩
theorem rRead (p x y v : Term) : Go (R p x y ⬝ t v) (p) (t v) := ⟨27,fun _xs => ⟨_,rfl⟩⟩
def zeroOut (p x y : Term) := payload 92 (frame p x ⬝ s y)
theorem zeroOutEq (p x y : Term) : Go (frame p x ⬝ s y) (x) (t (zeroOut p x y)) := ⟨92,fun _xs => ⟨_,rfl⟩⟩
theorem zeroOutVia (p x y : Term) : Via (zeroOut p x y) (x) := by
  exact ⟨fun v => ⟨8,fun _xs => ⟨_,rfl⟩⟩, fun v => ⟨7,fun _xs => ⟨_,rfl⟩⟩, fun v => ⟨6,fun _xs => ⟨_,rfl⟩⟩⟩
theorem zRead (p x y v : Term) : Go (zeroOut p x y ⬝ t v) (x) (t v) := ⟨9,fun _xs => ⟨_,rfl⟩⟩
def jump (p x y v : Term) := payload 128 (R p x y ⬝ sig v)
theorem jumpEq (p x y v : Term) : Go (R p x y ⬝ sig v) (x) (t (jump p x y v)) := ⟨128,fun _xs => ⟨_,rfl⟩⟩
theorem jumpVia (p x y v : Term) : Via (jump p x y v) (x) := by
  exact ⟨fun v => ⟨8,fun _xs => ⟨_,rfl⟩⟩, fun v => ⟨7,fun _xs => ⟨_,rfl⟩⟩, fun v => ⟨6,fun _xs => ⟨_,rfl⟩⟩⟩
theorem directE (p x y : Term) : Go (frame p x ⬝ e y) (y) (gate p x ⬝ e y) := ⟨24,fun _xs => ⟨_,rfl⟩⟩
theorem plainVia (a y : Term) : Via (plain a y) (y) := by
  exact ⟨fun v => ⟨9,fun _xs => ⟨_,rfl⟩⟩, fun v => ⟨8,fun _xs => ⟨_,rfl⟩⟩, fun v => ⟨7,fun _xs => ⟨_,rfl⟩⟩⟩
theorem plainT (a y v : Term) : Go (plain a y ⬝ t v) (a) (t v) := ⟨7,fun _xs => ⟨_,rfl⟩⟩
theorem viewVia (b y : Term) : Via (view b (t y)) (y) := by
  exact ⟨fun v => ⟨11,fun _xs => ⟨_,rfl⟩⟩, fun v => ⟨10,fun _xs => ⟨_,rfl⟩⟩, fun v => ⟨9,fun _xs => ⟨_,rfl⟩⟩⟩
theorem kVia (x : Term) : Via (K emit x) (x) := by
  exact ⟨fun v => ⟨12,fun _xs => ⟨_,rfl⟩⟩, fun v => ⟨11,fun _xs => ⟨_,rfl⟩⟩, fun v => ⟨10,fun _xs => ⟨_,rfl⟩⟩⟩
def afterK (x v : Term) := right (payload 31 (K emit x ⬝ t v))
theorem afterKEq (x v : Term) : Go (K emit x ⬝ t v) (x) (s (afterK x v)) := ⟨31,fun _xs => ⟨_,rfl⟩⟩
def afterStop (b y : Term) := right (payload 26 (stop b ⬝ t y))
theorem afterStopEq (b y : Term) : Go (stop b ⬝ t y) (y) (s (afterStop b y)) := ⟨26,fun _xs => ⟨_,rfl⟩⟩
def ot (x v : Term) := lastArg 15 (cell o x ⬝ t v)
theorem otEq (x v : Term) : Go (cell o x ⬝ t v) (x) (t (ot x v)) := ⟨15,fun _xs => ⟨_,rfl⟩⟩
def os (x v : Term) := lastArg 17 (cell o x ⬝ s v)
theorem osEq (x v : Term) : Go (cell o x ⬝ s v) (x) (t (os x v)) := ⟨17,fun _xs => ⟨_,rfl⟩⟩
def added (a b y : Term) := lastArg 29 (inc a b ⬝ t y)
theorem addedEq (a b y : Term) : Go (inc a b ⬝ t y) (a) (t (added a b y)) := ⟨29,fun _xs => ⟨_,rfl⟩⟩
theorem addedVia (a b y : Term) : Via (added a b y) (cell o (K emit (view b (t y)))) := by
  exact ⟨fun v => ⟨9,fun _xs => ⟨_,rfl⟩⟩, fun v => ⟨8,fun _xs => ⟨_,rfl⟩⟩, fun v => ⟨7,fun _xs => ⟨_,rfl⟩⟩⟩
theorem decCut (a b y : Term) : Go (dec a b ⬝ t y) (y) (d (req a b y)) := ⟨39,fun _xs => ⟨_,rfl⟩⟩
def decYes (a b y x : Term) := lastArg 44 (cell o x ⬝ d (req a b y))
theorem decYesEq (a b y x : Term) : Go (cell o x ⬝ d (req a b y)) (a) (t (decYes a b y x)) := ⟨44,fun _xs => ⟨_,rfl⟩⟩
theorem decYesVia (a b y x : Term) : Via (decYes a b y x) (x) := by
  exact ⟨fun v => ⟨29,fun _xs => ⟨_,rfl⟩⟩, fun v => ⟨27,fun _xs => ⟨_,rfl⟩⟩, fun v => ⟨25,fun _xs => ⟨_,rfl⟩⟩⟩
def decNo (a b y p x : Term) := payload 115 (frame p x ⬝ d (req a b y))
theorem decNoEq (a b y p x : Term) : Go (frame p x ⬝ d (req a b y)) (x) (t (decNo a b y p x)) := ⟨115,fun _xs => ⟨_,rfl⟩⟩
theorem decNoVia (a b y p x : Term) : Via (decNo a b y p x) (x) := by
  exact ⟨fun v => ⟨8,fun _xs => ⟨_,rfl⟩⟩, fun v => ⟨7,fun _xs => ⟨_,rfl⟩⟩, fun v => ⟨6,fun _xs => ⟨_,rfl⟩⟩⟩
theorem testCut (a b y : Term) : Go (test a b ⬝ t y) (y) (e (req a b y)) := ⟨35,fun _xs => ⟨_,rfl⟩⟩
def testYes (a b y x : Term) := lastArg 43 (cell o x ⬝ e (req a b y))
theorem testYesEq (a b y x : Term) : Go (cell o x ⬝ e (req a b y)) (a) (t (testYes a b y x)) := ⟨43,fun _xs => ⟨_,rfl⟩⟩
theorem testYesVia (a b y x : Term) : Via (testYes a b y x) (y) := by
  exact ⟨fun v => ⟨37,fun _xs => ⟨_,rfl⟩⟩, fun v => ⟨33,fun _xs => ⟨_,rfl⟩⟩, fun v => ⟨29,fun _xs => ⟨_,rfl⟩⟩⟩
def testNo (a b y p x : Term) := payload 113 (frame p x ⬝ e (req a b y))
theorem testNoEq (a b y p x : Term) : Go (frame p x ⬝ e (req a b y)) (x) (t (testNo a b y p x)) := ⟨113,fun _xs => ⟨_,rfl⟩⟩
theorem testNoVia (a b y p x : Term) : Via (testNo a b y p x) (x) := by
  exact ⟨fun v => ⟨8,fun _xs => ⟨_,rfl⟩⟩, fun v => ⟨7,fun _xs => ⟨_,rfl⟩⟩, fun v => ⟨6,fun _xs => ⟨_,rfl⟩⟩⟩
