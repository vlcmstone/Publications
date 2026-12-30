import F50Dispatch

/- The physical gap and the trailing reserve exchange a credit between
   neighbouring packets. The gap retains every negative answer. -/
namespace Fixed50.Reserves
open Bare Bare.Tree Relay Input Physical
open Machine (Eval Large)
open Segment (Seg)
open Digits (Skip)
open Packets (a b Packet extra send pad adjusted pack)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {p : Packet} {t : List Packet} {u w v y l r o : List Tree}
variable {s i j k n : Nat} {d : Bool}

def margin (p : Packet) (i : Nat) :=
  if extra p i = 0 then a p.gap
  else op A (mass A (extra p i)) :: a (p.gap-extra p i-1)
def start (p : Packet) (j : Nat) :=
  [op A (mass A j)] ++ a (p.pre-1-j)
def rim (p : Packet) (j : Nat) := start p j ++ a p.post ++ a p.rear
def core (p : Packet) (j : Nat) := p.front ++ rim p j

theorem form (p : Packet) (i j : Nat) :
    adjusted p i j = margin p i ++ core p j := by
  simp only [adjusted,margin,core,rim,start,a,List.replicate_add,List.append_assoc]

theorem mergeLarge (h : Large u) (f : Large w) : Large (u++w) :=
  fun x e => (List.mem_append.mp e).elim (h x) (f x)

theorem gapSpec (h : i ≤ p.pre) :
    Blank p.gap (margin p i) ∧ Emit (extra p i) (margin p i) ∧ Large (margin p i) := by
  unfold margin
  split
  next q => rw [q]; exact literals _
  next q =>
    have e := (Packets.supply p i h).2 q
    obtain ⟨f,g,m⟩ := (compressed (extra p i)).box
    obtain ⟨x,y,z⟩ := literals (p.gap-extra p i-1)
    have c := f.join x
    rw [show extra p i+1+(p.gap-extra p i-1)=p.gap by omega] at c
    exact ⟨c,g.join y,mergeLarge m z⟩

theorem startSpec (v : 0 < p.pre) (h : j ≤ p.pre-1) :
    Blank p.pre (start p j) ∧ Emit j (start p j) ∧ Large (start p j) := by
  obtain ⟨f,g,m⟩ := (compressed j).box
  obtain ⟨x,y,z⟩ := literals (p.pre-1-j)
  have c := f.join x
  rw [show j+1+(p.pre-1-j)=p.pre by omega] at c
  exact ⟨c,g.join y,mergeLarge m z⟩

theorem rimSpec (v : 0 < p.pre) (h : j ≤ p.pre-1) :
    Emit j (rim p j) ∧ Large (rim p j) := by
  obtain ⟨_,g,m⟩ := startSpec v h
  obtain ⟨_,y,z⟩ := literals p.post
  obtain ⟨_,k,f⟩ := literals p.rear
  exact ⟨(g.join y).join k,mergeLarge (mergeLarge m z) f⟩

theorem Valid.draw (f : Valid p s u) (h : Blank p.pre w) :
    Seg A p.front (w++a p.post) A [] [] := by
  obtain ⟨_,⟨g,e,c⟩,pay⟩ := f
  rw [e]
  intro l r d o t
  change Eval A (g::(b s++l)) ((w++a p.post)++r) d o
  rw [List.append_assoc]
  apply Eval.left
  apply c
  change Eval A ((b p.pre ++ G::u) ++ (b s++l)) (w++(a p.post++r)) d o
  rw [List.append_assoc,List.cons_append,← List.append_assoc u]
  exact h.skip _ _ (.left (pay l r t))

theorem toll (n : Nat) (k : 0<i) (f : Eval A (b i ++ l) r d o) :
    Eval A (b i ++ l) (b n ++ r) d o := by
  cases i with
  | zero => omega
  | succ i =>
    rw [b,List.replicate_succ,List.cons_append] at f ⊢
    cases f with
    | left f => exact .left (payB n f)

theorem Valid.bypass (f : Valid p s u) (h : j ≤ p.pre-1) :
    Skip (core p j) (s+1+p.rear) := by
  obtain ⟨k,⟨g,e,c⟩,pay⟩ := f
  have b0 := (startSpec k h).1
  intro l r d o t
  change Eval A (b (s+1+p.rear) ++ l) ((p.front ++ rim p j)++r) d o
  rw [e,show s+1+p.rear=s+p.rear+1 by omega,b,List.replicate_succ,List.replicate_add]
  simp only [rim,List.cons_append,List.append_assoc]
  apply Eval.left
  apply Eval.right
  apply c
  change Eval A ((b p.pre ++ G::u) ++ (b s++(b p.rear++l)))
    (b s ++ (start p j ++ (a p.post ++ (a p.rear++r)))) d o
  rw [List.append_assoc,List.cons_append,← List.append_assoc u]
  apply toll s k
  exact b0.skip _ _ (.left (pay _ _ (Hold.repeatA p.rear l r t)))

theorem Valid.peek (f : Valid p s u) (j : Nat) :
    Seg G [] (core p j) A (Call p u) (core p j) := by
  obtain ⟨_,⟨g,e,c⟩,_⟩ := f
  rw [core,e]
  intro l r d o t
  exact .peek (c _ _ t)

#print axioms Fixed50.Reserves.gapSpec
#print axioms Fixed50.Reserves.Valid.draw
#print axioms Fixed50.Reserves.Valid.bypass
#print axioms Fixed50.Reserves.Valid.peek
end Fixed50.Reserves
