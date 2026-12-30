import Return47
namespace Return47
open Head45 Head45.Term
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

def Out (u a x : Term) := ∃ z, Go u a (t z) ∧ Via z x
theorem beforeOut {u a b p x : Term} (g : Go u a b) (h : Out (a ⬝ b) p x) : Out u p x := by
  obtain ⟨z,k,r⟩ := h
  exact ⟨z,g.thenGo k,r⟩
def Sweep (u p x : Term) := ∀ v, Out (u ⬝ t v) p x
inductive Store (p x : Term) : Nat → Term → Prop where
  | base {y} : Via y (frame p x) → Store p x 0 y
  | add {n y z} : Via y (cell o z) → Store p x n z → Sweep z p x → Store p x (n+1) y

variable {p x y a b z : Term} {n : Nat}
theorem transfer (r : Via z y) (h : Store p x n y) : Store p x n z := by
  cases h with
  | base g => exact .base (r.chain g)
  | add g t1 t2 => exact .add (r.chain g) t1 t2

theorem flushPos (h : Store p x (n+1) y) (v : Term) : Out (y ⬝ s v) p x := by
  cases h with
  | @add _ _ u g _ sw =>
    exact beforeOut ((g.rs v).thenGo (osEq u v)) (sw _)

def raw (p x : Term) : Nat → Term
  | 0 => frame p x
  | n+1 => cell o (raw p x n)
theorem rawSweep (p x : Term) (n : Nat) : Sweep (raw p x n) p x := by
  induction n with
  | zero =>
    intro v
    exact ⟨R p x v,⟨170,pos p x v⟩,rVia p x v⟩
  | succ n ih =>
    intro v
    exact beforeOut (otEq (raw p x n) v) (ih _)
theorem rawStore (p x : Term) (n : Nat) : Store p x n (raw p x n) := by
  induction n with
  | zero => exact .base (ident _)
  | succ n ih => exact .add (ident _) ih (rawSweep _ _ _)

theorem plus (h : Store p x (n+1) y) (a b : Term) :
    Store p x (n+2) (added a b y) := by
  have v := viewVia b y
  refine .add (addedVia a b y) (transfer ((kVia _).chain v) h) ?_
  intro r
  exact beforeOut ((afterKEq (view b (t y)) r).thenGo (v.rs _)) (flushPos h _)

def minus (a b : Term) := dec (test a b) b
theorem onZero (h : Store p x 1 y) (a b : Term) : Out (minus a b ⬝ t y) x x := by
  cases h with
  | @add _ _ u r tail _ =>
    cases tail with
    | base l =>
      have k := (decCut (test a b) b y).thenGo (r.rd _)
      have m := k.thenGo (decYesEq (test a b) b y u)
      let q := decYes (test a b) b y u
      have j1 := (decYesVia (test a b) b y u).chain l
      have j2 := (m.thenGo (testCut a b q)).thenGo (j1.re _)
      exact ⟨_,j2.thenGo (testNoEq a b q p x),testNoVia a b q p x⟩
theorem onPos (h : Store p x (n+2) y) (a b : Term) :
    ∃ z, Go (minus a b ⬝ t y) a (t z) ∧ Store p x (n+1) z := by
  cases h with
  | @add _ _ u r tail _ =>
    have k := (decCut (test a b) b y).thenGo (r.rd _)
    have m := k.thenGo (decYesEq (test a b) b y u)
    let q := decYes (test a b) b y u
    have hq : Store p x (n+1) q := transfer (decYesVia _ _ _ _) tail
    cases hq with
    | @add _ _ w1 r1 t1 t2 =>
      have j2 := (m.thenGo (testCut a b q)).thenGo (r1.re _)
      exact ⟨_,j2.thenGo (testYesEq a b q w1),
        .add ((testYesVia a b q w1).chain r1) t1 t2⟩
