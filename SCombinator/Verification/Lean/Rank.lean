import Signal
namespace Rank
open Return47 hiding os
open Head45 Head45.Term Routes60 Indexed Dir Signal
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
structure Block where
  word : Wd
  pad : Nat
  cost : Nat
def Block.payload (c : Block) := os c.pad ++ bank ++ c.word
def Block.put (c : Block) := op A c.payload
def Block.mid (c : Block) := ls (c.cost+1) ++ [g0,b0,b0,c.put] ++ bank
def Block.up (c : Block) : Block :=
  ⟨a0::a0::op B c.mid::ls c.cost,3,3+c.cost⟩
def base (b : Bool) : Block := ⟨R b,if b then 7 else 6,if b then 10 else 8⟩
variable {u p q : Term} {l r : Wd} {c : Block}
structure Good (c : Block) : Prop where
  put : ∀ {u p q l r}, At u p q A (c.payload ++ l) (c.payload ++ r) →
    At u p q A l (ls 3 ++ (c.word ++ r))
  erase : ∀ {u p q l r} (n : Nat), At u p q A (ls c.cost ++ l) (ls n ++ (c.word ++ (bank ++ r))) →
    At u p q A l (ls 3 ++ r)
theorem baseRetire (b : Bool) (n : Nat)
    (a : At u p q A (b0::b0::b0::l) (ls n ++ (R b ++ a0::give 3::r))) :
    At u p q A l (os (if b then 3 else 1) ++ give 3::r) := by
  have j := rightStep (i:=B) (w:=ls 9 ++ [g0,b0,b0] ++ seqB b ++ bank)
    (lb (ra (lb (ra (drainL n (lb a))))))
  have f := drainL 8 (mirror b (l:=g0::b0::b0::seqB b ++ bank ++ l) (r:=ls 8 ++ a0::give 3::r)
    (rb (rb (cb (rg (drainL 9 j))))))
  have k := zerosL 3 (retain (i:=A) (w:=os 3) (lg (ra f)))
  exact neutral (choose b 3 (ra (lb (ra (lb k)))))
theorem basic (b : Bool) : Good (base b) := by
  constructor
  · intro u p q l r a
    unfold Block.payload at a; simp only [List.append_assoc] at a
    have v := la (la (neutral (zerosL (base b).pad a)))
    have j := left (i:=B) (w:=ls 9 ++ [g0,b0,b0] ++ seqB b ++ bank) v
    have f := mirror b (l:=g0::b0::b0::seqB b ++ bank ++ ls 8 ++ l)
      (r:=os (base b).pad ++ (bank ++ ((base b).word ++ r))) (rb (rb (cb (rg (drainL 9 j)))))
    have m : At u p q A (ls 8 ++ l) (os 3 ++ (bank ++ (R b ++ r))) := by
      cases b
      · have k := ra (lb (ra (lb (ca (lg (ra f))))))
        exact neutral (ca (lg (la (ca (lg (la k))))))
      · have k := ra (lb (ra (lb (ca (lg (ra f))))))
        exact neutral (ca (lg (la (ra (rb (cb (lg (markA k))))))))
    have z := lb (ra (lb (ra (lb (ra (lb (ra (lb m))))))))
    exact ra (lb (ra (lb (ra (lb (giveB 3 z))))))
  · intro u p q l r n a
    cases b
    · have h := baseRetire false n (r:=ls 3 ++ r) (l:=ls 5 ++ l) a
      exact ra (lb (ra (lb (ra (lb (giveB 3 (lb (ra (lb h)))))))))
    · have h := baseRetire true n (r:=ls 3 ++ r) (l:=ls 7 ++ l) a
      exact ra (lb (ra (lb (ra (lb (giveB 3 (pair 3 (lb h))))))))
theorem core (h : Good c) (a : At u p q B (c.mid ++ l) (c.mid ++ r)) :
    At u p q B (g0::b0::b0::c.put::bank ++ l) r := by
  simp only [Block.mid,List.append_assoc,List.cons_append,List.nil_append] at a
  have j := rb (rb (cb (rg (drainL (c.cost+1) a))))
  have m := h.put (rightStep (i:=A) (w:=c.payload) j)
  rw [show ls (c.cost+1) = ls c.cost ++ [b0] from List.replicate_succ',List.append_assoc] at m
  exact drainL 3 (lb (h.erase 3 m))
theorem ascend (h : Good c) : Good c.up := by
  constructor
  · intro u p q l r a
    have j := core h (left (i:=B) (w:=c.mid) (la (la (neutral (zerosL 3 a)))))
    have f := ra (lb (ra (lb (ca (lg (ra j))))))
    exact h.erase 3 (neutral (h.put (left (i:=A) (w:=c.payload) f)))
  · intro u p q l r n a
    change At u p q A (ls (3+c.cost) ++ l) _ at a
    rw [show ls (3+c.cost) = ls 3 ++ ls c.cost from addLs _ _ _, List.append_assoc] at a
    have j := core h (rightStep (i:=B) (w:=c.mid) (lb (ra (lb (ra (drainL n (lb a)))))))
    have f := zerosL 3 (retain (i:=A) (w:=os 3) (lg (ra (drainL c.cost j))))
    have m := ra (lb (ra (lb f)))
    exact h.erase 3 (neutral (h.put (left (i:=A) (w:=c.payload) m)))
def Scan (x y : Wd) := ∀ {u p q l}, At u p q A (b0::b0::l) x → At u p q A l y
def Read (x y : Wd) := ∀ {u p q l}, At u p q B (b0::b0::l) x → At u p q A l y
theorem more {x y : Wd} (n : Nat) (h : Good c) (s : Scan (a0::x) y) :
    Scan (a0::op B c.mid::(ls c.cost ++ (ls n ++ a0::a0::x))) (ls 3 ++ (c.word ++ y)) := by
  intro u p q l a
  have j := core h (rightStep (i:=B) (w:=c.mid) (lb (ra (lb a))))
  have f := ca (lg (ra (drainL n (drainL c.cost j))))
  exact neutral (h.put (left (i:=A) (w:=c.payload) (s f)))
def rank (b : Bool) : Nat → Block
  | 0 => base b
  | n+1 => (rank b n).up
theorem valid (b : Bool) (n : Nat) : Good (rank b n) := by
  induction n with
  | zero => exact basic b
  | succ _ ih => exact ascend ih
-- The input list is in physical order, newest first.
def store (gap offset : Nat) : Bits → Wd → Wd
  | [],z => z
  | b::w,z => ls gap ++ ((rank b (w.length+offset)).word ++ store gap offset w z)
theorem propagate {x y : Wd} (s : Scan (a0::x) y) (gap : Nat) (w : Bits) :
    ∃ z, store gap 1 w (ls gap ++ a0::a0::x) = ls gap ++ a0::a0::z ∧
      Scan (a0::z) (store 3 0 w y) := by
  induction w with
  | nil => exact ⟨x,rfl,s⟩
  | cons b w ih =>
    obtain ⟨z,e,h⟩ := ih
    rw [store,e]
    exact ⟨_,rfl,more gap (valid b w.length) h⟩
theorem shift {x y : Wd} (s : Scan (a0::x) y) (gap : Nat) (w : Bits) :
    Read (store gap 1 w (ls gap ++ a0::a0::x)) (store 3 0 w y) := by
  obtain ⟨z,e,h⟩ := propagate s gap w
  rw [e]
  exact fun a => h (ra (drainL gap a))
def front (b : Bool) (z : Wd) := a0::H b::(ls 8 ++ z)
theorem gate (b : Bool) (w : Bits) (r : Wd) :
    Scan (front b (os 4 ++ writer w::r)) (enc (if b then w else []) ++ a0::writer w::r) := by
  intro u p q l a
  have j := rightStep (i:=B) (w:=ls 9 ++ [g0,b0,b0] ++ seqB b ++ bank) (lb (ra (lb a)))
  have f := drainL 8 (mirror b (l:=g0::b0::b0::seqB b ++ bank ++ l) (r:=ls 8 ++ os 4 ++ writer w::r)
    (rb (rb (cb (rg (drainL 9 j))))))
  have k := ra (lb (ra (lb (ca (lg (ra f))))))
  cases b
  · exact neutral (ca (lg (la (ca (lg (la k))))))
  · have m := retain (i:=A) (w:=enc w ++ [a0]) (lg (la (ra (rb (cb (lg (markA k)))))))
    rw [List.append_assoc,List.append_assoc] at m
    exact neutral (la (idle w m))
theorem splitStore (gap i : Nat) (b : Bool) (w : Bits) (z : Wd) :
    store gap i (w ++ [b]) z = store gap (i+1) w (ls gap ++ ((rank b i).word ++ z)) := by
  induction w with
  | nil => simp [store]
  | cons a w ih => simp only [store,List.cons_append,List.length_append,List.length_cons,List.length_nil,ih,
      show w.length + 1 + i = w.length + (i+1) by omega]
def fifo (gap : Nat) (w : Bits) (z : Wd) := store gap 0 w.reverse z
theorem arbitrary (gap : Nat) (b : Bool) (w v : Bits) (r : Wd) :
    Read (fifo gap (b::w) (os 4 ++ writer v::r))
      (fifo 3 w (enc (if b then v else []) ++ a0::writer v::r)) := by
  unfold fifo
  rw [List.reverse_cons,splitStore]
  exact shift (gate b v r) gap w.reverse
#print axioms arbitrary
def jobs : Bits → Wd
  | [] => []
  | b::w => jobs w ++ [(rank b w.length).put] ++ bank
def due : Bits → Nat
  | [] => 0
  | b::w => due w + (1+(rank b w.length).cost)
theorem installAll (w : Bits) (a : At u p q A (jobs w ++ l) r) :
    At u p q A l (store 3 0 w r) := by
  induction w generalizing l with
  | nil => exact a
  | cons b w ih =>
    rw [jobs,List.append_assoc,List.append_assoc] at a
    exact neutral ((valid b w.length).put (left (i:=A) (w:=(rank b w.length).payload) (ih a)))
theorem clearAll (w : Bits) (n : Nat)
    (a : At u p q A (ls (due w) ++ l) (ls n ++ (jobs w ++ r))) :
    ∃ m, At u p q A l (ls m ++ r) := by
  induction w generalizing n l r with
  | nil => exact ⟨n,a⟩
  | cons d v hv =>
    rw [due, jobs, List.append_assoc,List.append_assoc,ls,addLs,List.append_assoc] at a
    obtain ⟨m,e⟩ := hv _ a
    rw [Nat.add_comm 1,List.replicate_succ,List.cons_append] at e
    have j := (valid d v.length).put (rightStep (i:=A) (w:=(rank d v.length).payload)
      (drainL m (lb e)))
    exact ⟨3,(valid d v.length).erase 3 j⟩
def plan (w : Bits) (k : Nat) := ls (due w.reverse + 1) ++ (jobs w.reverse ++ Indexed.os (k+1))
def engine (w : Bits) (k : Nat) := op A (plan w k)
theorem refill (w : Bits) (k : Nat)
    (a : At u p q A (plan w k ++ l) (plan w k ++ r)) :
    At u p q A l (fifo 3 w (os k ++ r)) := by
  unfold plan at a
  simp only [List.append_assoc] at a
  have eq : ls (due w.reverse + 1) = ls (due w.reverse) ++ [b0] := List.replicate_succ'
  rw [eq,List.append_assoc,← eq] at a
  obtain ⟨m,e⟩ := clearAll w.reverse (due w.reverse+1) a
  exact zerosL (k+1) (installAll w.reverse (ra (drainL m (lb e))))
theorem launch (w : Bits) (k : Nat) (r : Wd) :
    Scan (front true (os 4 ++ engine w k::r)) (fifo 3 w (os k ++ engine w k::r)) := by
  intro u p q l a
  have j := rightStep (i:=B) (w:=ls 9 ++ [g0,b0,b0] ++ seqB true ++ bank) (lb (ra (lb a)))
  have f := drainL 8 (mirror true (l:=g0::b0::b0::seqB true ++ bank ++ l) (r:=ls 8 ++ os 4 ++ engine w k::r)
    (rb (rb (cb (rg (drainL 9 j))))))
  have m := ra (lb (ra (lb (ca (lg (ra f))))))
  exact neutral (refill w k (retain (i:=A) (w:=plan w k) (lg (la (ra (rb (cb (lg (markA m)))))))))
def cost (b : Bool) : Nat := if b then 4 else 3
def stock : Bits → Nat
 | [] => 4
 | b::w => cost b + stock w
theorem debit (b : Bool) (k : Nat) (r : Wd) :
    Scan (front b (os (cost b + (k+1)) ++ r)) (os (k+1) ++ r) := by
  intro u p q l a
  have j := rightStep (i:=B) (w:=ls 9 ++ [g0,b0,b0] ++ seqB b ++ bank) (lb (ra (lb a)))
  have f := drainL 8 (mirror b (l:=g0::b0::b0::seqB b ++ bank ++ l) (r:=ls 8 ++ os (cost b + (k+1)) ++ r)
    (rb (rb (cb (rg (drainL 9 j))))))
  change At u p q B _ (os (cost b + (k+1)) ++ r) at f
  rw [show os (cost b + (k+1)) = os (cost b) ++ os (k+1) from addLs _ _ _, List.append_assoc] at f
  cases b
  · have m := ra (lb (ra (lb (ca (lg (ra f))))))
    exact neutral (ca (lg (la (ca (lg (la m))))))
  · have m := ra (lb (ra (lb (ca (lg (ra f))))))
    exact neutral (ca (lg (la (ra (rb (cb (lg (markA m))))))))
def roundData (w : Bits) (r : Wd) := fifo 3 (w ++ [true]) (os (stock w) ++ r)
theorem advance (b : Bool) (w : Bits) (r : Wd) :
    Read (roundData (b::w) r) (roundData w r) := by
  unfold roundData fifo
  rw [List.cons_append,List.reverse_cons,splitStore,stock]
  have h : stock w > 0 := by cases w <;> simp [stock,cost] <;> split <;> omega
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
  rw [e]
  intro u p q l a
  exact shift (debit b k r) 3 (w ++ [true]).reverse a
theorem reset (w : Bits) (r : Wd) :
    Read (roundData [] (engine (w ++ [true]) (stock w)::r))
      (roundData w (engine (w ++ [true]) (stock w)::r)) := by
  intro u p q l a
  exact launch (w ++ [true]) (stock w) r (ra (drainL 3 a))
def Recur (x : Term) (tail : Term) (w : Wd) := Next x loop ∧ Right tail w x
theorem step {x tail : Term} {a b : Wd} (s : Read a b) (h : Recur x tail a) :
    ∃ z m, Pre (3+m) (loop ⬝ t x) loop (t z) ∧ Recur z tail b := by
  let v := Bank49.relay x
  have t0 : Pre 3 (loop ⬝ t x) ctrl v := fun _ => ⟨_,rfl⟩
  have left0 : Left loop [] v := fun j =>
    (show Go (v ⬝ t j) x (t j) from ⟨11,fun _ => ⟨_,rfl⟩⟩).thenGo (h.1 j)
  have f : Via v x := ⟨fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩,
    fun _ => ⟨10,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩⟩
  have d0 := act (i:=B) (w:=ls 2) (u:=ctrl ⬝ v) (x:=v)
    ⟨0,fun _ => ⟨_,rfl⟩⟩ left0 (passR f h.2)
  obtain ⟨z,go,back,data⟩ := s (l:=[]) (drainL 2 d0)
  obtain ⟨m,pm⟩ := go.thenGo (back z)
  exact ⟨z,m,Preserve.timed t0 pm,back,data⟩
theorem consume (w : Bits) (r : Wd) {x tail : Term} (h : Recur x tail (roundData w r)) :
    ∃ z m, 3*w.length ≤ m ∧ Pre m (loop ⬝ t x) loop (t z) ∧ Recur z tail (roundData [] r) := by
  induction w generalizing x with
  | nil => exact ⟨x,0,by simp,fun _ => ⟨_,rfl⟩,h⟩
  | cons b w ih =>
    obtain ⟨y,i,g,d⟩ := step (advance b w r) h
    obtain ⟨z,m,le,f,e⟩ := ih d
    exact ⟨z,3+i+m,by simp only [List.length_cons]; omega,Preserve.timed g f,e⟩
def data (w : Bits) := roundData w [engine (w ++ [true]) (stock w)]
def source (w : Bits) (tail : Term := S) := seed loop tail [] (data w)
theorem forever (w : Bits) (n : Nat) (tail : Term := S) :
    ∃ z m, (3*w.length+3)*n ≤ m ∧ Pre m (source w tail) loop (t z) ∧ Recur z tail (data w) := by
  induction n with
  | zero =>
    obtain ⟨x,g,b,d0⟩ := start loop tail [] (data w)
    obtain ⟨i,f⟩ := g.thenGo (b x)
    exact ⟨x,i,by simp,f,b,d0⟩
  | succ n ih =>
    obtain ⟨x,m,k,g,h⟩ := ih
    obtain ⟨y,j,l,f,e⟩ := consume w _ h
    obtain ⟨z,i,u,v⟩ := step (reset w []) e
    exact ⟨z,m+j+(3+i),by rw [Nat.mul_succ]; omega,Preserve.timed (Preserve.timed g f) u,v⟩
#print axioms forever
def Clean (x : Wd) := ∀ a ∈ x, Closed a
@[simp] theorem clNil : Clean [] := by simp [Clean]
@[simp] theorem clCons (a : Term) (xs : Wd) : Clean (a::xs) ↔ Closed a ∧ Clean xs := by
  simp [Clean]
@[simp] theorem clCat (a b : Wd) : Clean (a++b) ↔ Clean a ∧ Clean b := by
  simp [Clean,or_imp,forall_and]
@[simp] theorem clO : Closed a0 := by trivial
@[simp] theorem clL : Closed b0 := by trivial
@[simp] theorem clG : Closed g0 := by trivial
@[simp] theorem clOs (n : Nat) : Clean (os n) := by induction n <;> simp_all [os,List.replicate_succ]
@[simp] theorem clLs (n : Nat) : Clean (ls n) := by induction n <;> simp_all [ls,List.replicate_succ]
theorem cleanMake {x : Term} (k : Closed x) {v : Wd} (z : Clean v) : Closed (make v x) := by
  induction v generalizing x with
  | nil => exact k
  | cons a v ih =>
    rw [clCons] at z
    exact ih (by simp [row,install,delta,Closed,z.1,k]) z.2
theorem cleanOp (i : Dir) {v : Wd} (h : Clean v) : Closed (op i v) :=
  cleanMake (x:=cmd i) (by cases i <;> first | exact clO | exact clL | exact clG) h
@[simp] theorem clBank : Clean bank := by
  have g : Closed (give 3) := cleanOp A (clOs _)
  simp [bank,g]
theorem cleanRank (b : Bool) (n : Nat) : Clean (rank b n).word := by
  induction n with
  | zero =>
    have t : Closed (Signal.tag b) := by cases b; exact clO; exact cleanOp A (by simp)
    have h : Closed (H b) := cleanOp B (by simp [seqB,t])
    change Clean (R b)
    simp [Signal.R,h]
  | succ n ih =>
    have t : Closed (rank b n).put := cleanOp A (by simp [Block.payload,ih])
    have m : Closed (op B (rank b n).mid) := cleanOp B (by simp [Block.mid,t])
    simp [rank,Block.up,m]
theorem cleanJobs (v : Bits) : Clean (jobs v) := by
  induction v with
  | nil => exact clNil
  | cons b v h =>
    have t : Closed (rank b v.length).put := cleanOp A (by simp [Block.payload,cleanRank])
    simp [jobs,h,t]
theorem cleanStore (w : Bits) (r : Wd) (h : Clean r) : Clean (store 3 0 w r) := by
  induction w <;> simp_all [store,cleanRank]
theorem sealed (w : Bits) : Closed (source w) := by
  have f : Closed (engine (w ++ [true]) (stock w)) := cleanOp A (by simp [plan,cleanJobs])
  have a : Clean (data w) := cleanStore _ _ (by simp [f])
  have m : ∀ v, Clean v → Closed (cells v S) := by
    intro v
    induction v with
    | nil => exact fun _ => True.intro
    | cons b v ih =>
      rw [clCons]
      intro h
      simp [cells,cell,delta,t,Closed,h.1,ih h.2]
  have k : Closed ctrl := cleanOp B (clLs _)
  simp [source,seed,plain,loop,Bank49.perm,delta,t,o,f0,Closed,m _ a,cells,k]
theorem loadWord (input target : Bits) (tail : Term) :
    ∃ z m, 3*input.length+3 ≤ m ∧
      Pre m (seed loop tail [] (roundData input [engine (target ++ [true]) (stock target)]))
        loop (t z) ∧ Recur z tail (data target) := by
  obtain ⟨x,g,b,d0⟩ := start loop tail [] (roundData input [engine (target ++ [true]) (stock target)])
  obtain ⟨i,f⟩ := g.thenGo (b x)
  obtain ⟨y,j,l,v,e⟩ := consume input _ (x:=x) (tail:=tail) ⟨b,d0⟩
  obtain ⟨z,k,h,a⟩ := step (reset target []) e
  exact ⟨z,i+j+(3+k),by omega,Preserve.timed (Preserve.timed f v) h,a⟩
theorem detour {y : Term} (v : Bits) (h : Multi.Reach (source v) y) (n : Nat) :
    ∃ z m xs w, (3*v.length+3)*n ≤ m ∧ Pre m (source v) loop (t z) ∧ Recur z S (data v) ∧
      Multi.Reach y w ∧ Multi.Reach (plug loop (t z::xs)) w := by
  obtain ⟨z,m,k,f,b⟩ := forever v n
  obtain ⟨xs,g⟩ := f []
  have a := sound g
  rw [treeSp,treeSp] at a
  obtain ⟨w,r,s⟩ := Multi.join h (Multi.liftHead a)
  exact ⟨z,m,xs,w,k,f,b,r,s⟩
#print axioms sealed
#print axioms loadWord
#print axioms detour
def zeros : Bits → Nat
 | [] => 0
 | b::w => (if b then 0 else 1) + zeros w
theorem budget (v : Bits) : stock v + zeros v = 4*v.length + 4 := by
  induction v with
  | nil => rfl
  | cons b v h => cases b <;> simp only [stock,cost,zeros,List.length_cons] <;> simp <;> omega
def selectData (v w : Bits) :=
  fifo 3 (v ++ [true]) (os (4*v.length+4) ++ [engine (w ++ [true]) (stock w)])
def outcome (v w : Bits) :=
  if zeros v = 0 then data w else os (zeros v) ++ [engine (w ++ [true]) (stock w)]
theorem conjunction (v w : Bits) (tail : Term) :
    ∃ z m, 3*v.length+3 ≤ m ∧
      Pre m (seed loop tail [] (selectData v w)) loop (t z) ∧ Recur z tail (outcome v w) := by
  let e := engine (w ++ [true]) (stock w)
  have he : selectData v w = roundData v (os (zeros v) ++ [e]) := by
    unfold selectData roundData
    rw [← budget v,show os (stock v + zeros v) = os (stock v) ++ os (zeros v) from addLs _ _ _,List.append_assoc]
  rw [he]
  obtain ⟨x,g,b,d0⟩ := start loop tail [] (roundData v (os (zeros v) ++ [e]))
  obtain ⟨i,f⟩ := g.thenGo (b x)
  obtain ⟨y,j,l,h,a⟩ := consume v _ (x:=x) (tail:=tail) ⟨b,d0⟩
  have finalStep : Read (roundData [] (os (zeros v) ++ [e])) (outcome v w) := by
    unfold outcome
    cases t : zeros v with
    | zero => exact reset w []
    | succ k =>
      rw [ite_eq_right (Nat.succ_ne_zero _)]
      intro u p q l j
      have r : os 4 ++ (os (k+1) ++ [e]) = os (cost true + (k+1)) ++ [e] := by
        rw [← List.append_assoc,os,os,← addLs]; rfl
      have m : At u p q A (b0::b0::l) (front true (os 4 ++ (os (k+1) ++ [e]))) :=
        ra (drainL 3 j)
      rw [r] at m
      exact debit true k [e] m
  obtain ⟨z,k,h2,a2⟩ := step finalStep a
  exact ⟨z,i+j+(3+k),by omega,Preserve.timed (Preserve.timed f h) h2,a2⟩
#print axioms conjunction
end Rank
