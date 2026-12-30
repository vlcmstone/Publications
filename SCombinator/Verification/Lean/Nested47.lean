import Simulation47
namespace Return47
open Head45 Head45.Term
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
def build (a p : Term) := [T,t (S ⬝ a)] ++ rows o ++ [w,S,s p,S,d S] ++ rows special
def init (c : Term) : Nat → Term
  | 0 => install o [T,t (S ⬝ c)]
  | n+1 => install (init c n) (row o)
def call (c a p b : Term) (m : Nat) := cell (install (init c (m+1)) (build a p)) b
def saved (a b y : Term) := plain a (view b (t y))
def top (c p x : Term) (n : Nat) := plain c (raw p x n)
theorem initOK (c p x : Term) (m k : Nat) :
    Go (init c m ⬝ raw p x k) c (t (top c p x (k+m))) := by
  induction m generalizing k with
  | zero => exact ⟨14,fun _xs => ⟨_,rfl⟩⟩
  | succ m ih =>
    have h : Go (init c (m+1) ⬝ raw p x k) (init c m) (raw p x (k+1)) :=
      ⟨6,fun _xs => ⟨_,rfl⟩⟩
    rw [show k+(m+1) = k+1+m by omega]
    exact h.thenGo (ih (k+1))
theorem start (c a p b y : Term) (m : Nat) :
    Go (call c a p b m ⬝ t y) c (t (top c p (saved a b y) (m+1))) := by
  have h : Go (call c a p b m ⬝ t y) (init c (m+1)) (frame p (saved a b y)) :=
    ⟨29,fun _xs => ⟨_,rfl⟩⟩
  have i := initOK c p (saved a b y) (m+1) 0
  rw [Nat.zero_add] at i
  exact h.thenGo i

inductive Prog where
  | fin
  | up (r : Prog)
  | down (r : Prog)
  | look (r : Prog)
  | sub (m : Nat) (body neg pos : Prog)
open Prog

def eval : Prog → Nat → Bool
  | fin, n => decide (n ≠ 0)
  | up r, n => eval r (n+1)
  | down _, 0 => false
  | down r, n+1 => eval r n
  | look _, 0 => false
  | look r, n+1 => eval r (n+1)
  | sub m c a p, n => if eval c m then eval p n else eval a n

def code (b : Term) : Prog → Term
  | fin => minus (stop b) b
  | up r => inc (code b r) b
  | down r => minus (code b r) b
  | look r => minus (inc (code b r) b) b
  | sub m c a p => call (code b c) (code b a) (code b p) b m

def Correct (c : Prog) := ∀ (b p x y : Term) (n : Nat), Store p x (n+1) y →
    Out (code b c ⬝ t y) (if eval c n then p else x) x
theorem invoke {c : Prog} (h : Correct c) (a p b y : Term) (m : Nat) :
    Out (call (code b c) a p b m ⬝ t y) (if eval c m then p else a) y := by
  let x := saved a b y
  have hs : Store p x (m+1) (top (code b c) p x (m+1)) :=
    transfer (plainVia _ _) (rawStore _ _ _)
  have ex := beforeOut (start (code b c) a p b y m) (h b p x _ m hs)
  obtain ⟨z,g,v⟩ := ex
  have vy := v.chain ((plainVia a _).chain (viewVia b y))
  cases hval : eval c m <;> rw [hval] at g
  · exact ⟨z,g.thenGo (plainT a (view b (t y)) z),vy⟩
  · exact ⟨z,g,vy⟩

theorem correct (c : Prog) : Correct c := by
  induction c with
  | fin =>
    intro b p x y n h
    cases n with
    | zero => exact onZero h (stop b) b
    | succ n =>
      obtain ⟨z,g,hz⟩ := onPos h (stop b) b
      exact beforeOut (g.thenGo (afterStopEq b z)) (flushPos hz _)
  | up r ih =>
    intro b p x y n h
    exact beforeOut (addedEq (code b r) b y) (ih b p x _ _ (plus h _ _))
  | down r ih =>
    intro b p x y n h
    cases n with
    | zero => exact onZero h (code b r) b
    | succ n =>
      obtain ⟨z,g,hz⟩ := onPos h (code b r) b
      exact beforeOut g (ih b p x z n hz)
  | look r ih =>
    intro b p x y n h
    cases n with
    | zero => exact onZero h (inc (code b r) b) b
    | succ n =>
      obtain ⟨z,g,hz⟩ := onPos h (inc (code b r) b) b
      exact beforeOut (g.thenGo (addedEq (code b r) b z)) (ih b p x _ _ (plus hz _ _))
  | sub m child neg pos ih ia ip =>
    intro b p x y n h
    obtain ⟨z,g,v⟩ := invoke ih (code b neg) (code b pos) b y m
    cases he : eval child m
    · simp only [he, Bool.false_eq_true, ite_false] at g
      rw [eval,he]; exact beforeOut g (ia b p x z n (transfer v h))
    · simp only [he, ite_true] at g
      rw [eval,he]; exact beforeOut g (ip b p x z n (transfer v h))

theorem nested (c : Prog) (a p b y : Term) (m : Nat) :
    Out (call (code b c) a p b m ⬝ t y) (if eval c m then p else a) y :=
  invoke (correct c) a p b y m
#print axioms nested
end Return47
