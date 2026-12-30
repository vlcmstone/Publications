import F50Transfer

/- Taking a retained call and spending a request are different modes.
   Reach records the number of unspent B instructions after the strip. -/
namespace Fixed50.Reserves
open Bare Bare.Tree Relay Input Physical Boundaries
open Machine (Eval Large)
open Segment (Seg)
open Digits (Skip)
open Packets (a b Packet)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {p : Packet} {u w v y l r o : List Tree}
variable {s i j k n : Nat} {d : Bool}

def addr (n : Nat) := b n ++ [G]
def Reach (w : List Tree) (i j : Nat) (tail : List Tree) :=
  Seg A (addr i) w A (addr j ++ tail) []
def Silent (w : List Tree) (i : Nat) :=
  ∃ o, Eval A (b i ++ [G,B]) w false o

theorem travel (h : Skip w n) (i : Nat) (l : List Tree)
    (e : Eval A (b i ++ l) r d o) : Eval A (b (n+i) ++ l) (w++r) d o := by
  rw [b,List.replicate_add,List.append_assoc]
  exact h _ _ e

theorem Reach.before (g : Reach v i j u) (f : Skip w n) :
    Reach (w++v) (n+i) j u := by
  intro l r d o h
  change Eval A ((b (n+i) ++ [G]) ++ l) ((w++v)++r) d o
  rw [List.append_assoc,List.append_assoc]
  have k := g l r h
  change Eval A ((b i ++ [G]) ++ l) (v++r) d o at k
  rw [List.append_assoc] at k
  exact travel f i _ k

theorem Reach.after (g : Reach w i (n+j) u) (f : Skip v n) :
    Reach (w++v) i j u := by
  intro l r d o h
  change Eval A ((addr j ++ u) ++ l) r d o at h
  change Eval A (addr i ++ l) ((w++v)++r) d o
  rw [List.append_assoc]
  apply g
  change Eval A ((addr (n+j) ++ u) ++ l) (v++r) d o
  simp only [addr,List.append_assoc] at h ⊢
  exact travel f j _ h

theorem Silent.before (g : Silent v i) (f : Skip w n) :
    Silent (w++v) (n+i) := by
  obtain ⟨o,h⟩ := g
  exact ⟨o,travel f i _ h⟩

theorem Silent.after (g : Silent w i) (v : List Tree) : Silent (w++v) i := by
  obtain ⟨o,h⟩ := g
  exact ⟨_,Machine.frame h v⟩

theorem Blank.silent (f : Blank n w) (i : Nat) (k : i<n) : Silent w i := by
  obtain ⟨o,h⟩ := f.absent i k []
  rw [List.append_nil] at h
  exact ⟨_,h⟩

theorem Valid.reach (f : Valid p s u) (h : j ≤ p.pre-1)
    (e : p.pre = (s+1+p.rear)+n) : Reach (core p j) 0 n u := by
  intro l r d o q
  change Eval A ((addr n ++ u) ++ l) r d o at q
  apply Eval.left
  apply f.peek j
  change Eval A ((b p.pre ++ G::u) ++ l) (core p j ++ r) d o
  simp only [addr,List.append_assoc,List.singleton_append,e] at q ⊢
  rw [List.cons_append]
  exact travel (f.bypass h) n _ q

theorem initiate {q : Line} (k : q.probe=0) (p0 : 0<i)
    (h : Eval A ((b i ++ [G,B]) ++ l) r d o) :
    Eval (question q i) l r d o := by
  rw [question,ite_eq_left k]
  have z : Large [G,B] := by
    intro x e
    simp at e
    rcases e with rfl|rfl
    · exact Invoice.large .peek
    · exact Invoice.large .right
  apply lever _ z
  cases i with
  | zero => omega
  | succ i =>
    rw [b,List.replicate_succ,List.cons_append,List.cons_append,List.append_assoc] at h
    cases h with
    | left h => exact .right (.peek (.right h))

theorem reject {q : Line} (k : q.probe=0) (p0 : 0<i)
    (h : Silent w i) : ∃ o, Eval (question q i) [] w false o := by
  obtain ⟨o,g⟩ := h
  exact ⟨o,initiate k p0 (by rw [List.append_nil]; exact g)⟩

theorem submit {q : Line} (k : q.probe=0) (p0 : 0<i)
    (h : Reach w i j (demand q)) (f : Reach v j n u) (k0 : q ∈ rows) :
    Seg (question q i) [] (w++v) A ((addr n ++ u) ++ testAt q) [] := by
  intro l r d o x
  change Eval (question q i) l ((w++v)++r) d o
  rw [List.append_assoc]
  apply initiate k p0
  have g := f (testAt q ++ l) r (by
    change Eval A ((addr n++u)++(testAt q++l)) r d o
    rw [← List.append_assoc]
    exact x)
  have e := h (B::l) (v++r) (by
    change Eval A ((addr j++demand q)++(B::l)) (v++r) d o
    rw [List.append_assoc,show demand q ++ B::l = testAt q ++ l by
      rw [← tested q k0,List.append_assoc]; rfl]
    exact g)
  change Eval A ((b i ++ [G]) ++ B::l) (w++(v++r)) d o at e
  rw [List.append_assoc] at e ⊢
  exact e

#print axioms Fixed50.Reserves.Valid.reach
#print axioms Fixed50.Reserves.submit
#print axioms Fixed50.Reserves.reject
end Fixed50.Reserves
