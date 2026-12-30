import Cross139
namespace Shuttle140
open Head45 Head45.Term Return47 Routes60 Dir Bank49 Indexed Grove DoubleLog RestoreLog
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
def unary : Nat → Wd
 | 0 => [a0]
 | n+1 => b0 :: a0 :: unary n
def save (cmd x : Term) := S ⬝ (S ⬝ cmd) ⬝ s x
def enter (cmd y : Term) := install g0 [S,S ⬝ (S ⬝ cmd),s y]
def pair (cmd x y : Term) := Cross139.link (save cmd x) y
theorem makePair (cmd x y : Term) :
 Pre 6 (enter cmd y ⬝ t x) g0 (pair cmd x y) := fun _ => ⟨_,rfl⟩
variable {x y p q u : Term} {n : Nat} {a : Bits}
theorem take (h : At u p q C [] (unary n)) : At u p q A [] (unary (n-1)) := by
 cases n
 · exact ca h
 · exact ra (rb (cb h))
theorem swap (cmd x : Term) (h : Right q (unary n) y) :
 ∃ z, Go (enter cmd y ⬝ t x) cmd (H x z) ∧ Right q (unary (n-1)) z := by
 have b := Cross139.into (save cmd x) y
 have f := act (i:=C) (w:=[]) (show Go (enter cmd y ⬝ t x) g0 (pair cmd x y) from
   ⟨6,makePair _ _ _⟩) (show Left (save cmd x) [] (pair cmd x y) from b.1) (passR b.2 h)
 obtain ⟨z,g,l,r⟩ := take f
 have k : Next z (save cmd x) := l
 exact ⟨z,(g.thenGo (k z)).thenGo ⟨2,fun _ => ⟨_,rfl⟩⟩,r⟩
theorem again (cmd : Term) (h : Right q (unary n) y) (hx : Right (cap p S) (data a) x) :
 ∃ z, Go (enter cmd y ⬝ t x) cmd (H x z) ∧ Right q (unary (n-1)) z ∧
   Right (cap p S) (data a) (H x z) ∧
   ∀ v, Pre 37 (H x z ⬝ Cross139.ask v) z (Cross139.ask v) := by
 obtain ⟨z,g,r⟩ := swap cmd x h
 exact ⟨z,g,r,passR (Preserve.hv _ _) hx,fun _ _ => ⟨_,rfl⟩⟩
#print axioms swap
#print axioms again
def leftPort (y : Term) (f : Act) := enter (Split134.instr f) y
def launch (y p : Term) (f : Act) (a : Bits) :=
 writer 1 true ⬝ plain (leftPort y f) (Cross139.store p a)
def first (y p : Term) (f : Act) (a : Bits) :=
 Cross139.inc (plain (leftPort y f) (Cross139.store p a))
theorem credit (y p : Term) (f : Act) (a : Bits) :
 let v := first y p f a
 Pre 537 (launch y p f a) (leftPort y f) (t v) ∧
 Split134.State (leftPort y f) p (a ++ [true]) v := by
 refine ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨23,fun _ => ⟨_,rfl⟩⟩,?_⟩
 rw [data,RestoreLog.cat,List.append_assoc]
 exact Cross139.keep (passR (plainVia _ _) (Cross139.stored p a))
def trace (a : Bits) := a ++ [true,false]
theorem roundTrip (h : Right q (unary n) y) (p : Term) (a : Bits) :
 let f := RestoreLog.consume
 let v := first y p f a
 ∃ z, Go (launch y p f a) (Split134.instr f) (H v z) ∧
   Right q (unary (n-1)) z ∧ Split134.State (leftPort y f) p (a++[true]) (H v z) ∧
   ∃ w, Go (Split134.instr f ⬝ H v z) (leftPort y f) (t w) ∧
     Split134.State (leftPort y f) p (trace a) w := by
 intro f v
 obtain ⟨g,b,c⟩ := credit y p f a
 obtain ⟨z,j,r,u,_⟩ := again (Split134.instr f) h c
 have k : Split134.State (leftPort y f) p (a++[true]) (H v z) :=
   ⟨fun i => (ht _ _ i).thenGo (b i),u⟩
 obtain ⟨w,m,_,d,e⟩ := Split134.commit f k
 have l : bit (a ++ [true]) = false := by simp [bit,RestoreLog.val,List.foldl_append,change]
 rw [Split134.dest,l] at d e
 rw [RestoreLog.next,l] at e
 refine ⟨z,(show Go (launch y p f a) (leftPort y f) (t v) from ⟨537,g⟩).thenGo j,r,k,w,⟨m,d⟩,?_⟩
 simpa [f,RestoreLog.consume,trace] using e
#print axioms credit
#print axioms roundTrip
def src (n : Nat) (q : Term) := cells (unary n) q
theorem init (n : Nat) (q : Term) : Right q (unary n) (src n q) := by
 simpa [src] using pushR (unary n) (show Right q [] q from ident _)
def decs (a : Bits) (i : Nat) := (a ++ [true]) ++ List.replicate i false
theorem balance (a : Bits) (i : Nat) :
 RestoreLog.val (decs a i) = RestoreLog.val a + 1 - i := by
 induction i with
 | zero => simp [decs,RestoreLog.val,List.foldl_append,change]
 | succ i ih =>
   have h : decs a (i+1) = decs a i ++ [false] := by simp [decs,List.replicate_succ',List.append_assoc]
   rw [h,show RestoreLog.val (decs a i ++ [false]) = RestoreLog.val (decs a i) - 1 by
     simp [RestoreLog.val,List.foldl_append,change],ih]
   omega
def port (n : Nat) (q : Term) := leftPort (src n q) consume
def seed (a : Bits) (n : Nat) (p q : Term) := launch (src n q) p consume a
theorem stages (a : Bits) (n : Nat) (p q : Term) (i : Nat) (hi : i ≤ RestoreLog.val a + 1) :
 ∃ x j, 537+12*i ≤ j ∧ Pre j (seed a n p q) (port n q) (t x) ∧
   Split134.State (port n q) p (decs a i) x := by
 induction i with
 | zero =>
   obtain ⟨g,b⟩ := credit (src n q) p consume a
   exact ⟨_,537,by simp,g,by simpa [decs,port] using b⟩
 | succ i ih =>
   obtain ⟨x,j,b,g,l,r⟩ := ih (by omega)
   obtain ⟨z,⟨k,d⟩,_⟩ := swap (Split134.instr consume) x (init n q)
   have s : Split134.State (port n q) p (decs a i) (H x z) :=
     ⟨fun v => (ht _ _ v).thenGo (l v),passR (Preserve.hv _ _) r⟩
   obtain ⟨w,m,bm,e,f⟩ := Split134.commit consume s
   have h : bit (decs a i) = false := by simp [bit,balance]; omega
   rw [Split134.dest,h] at e f
   rw [RestoreLog.next,h] at f
   refine ⟨w,j+(k+m),by omega,Preserve.timed g (Preserve.timed d e),?_⟩
   simpa [decs,consume,List.replicate_succ',List.append_assoc] using f
theorem reads (a : Bits) (n : Nat) (p q : Term) (i : Nat) (hi : i ≤ RestoreLog.val a + 1) :
 ∃ x z j, 537+12*i ≤ j ∧ Pre j (seed a n p q) (Split134.instr consume) (H x z) ∧
   Split134.State (port n q) p (decs a i) (H x z) ∧ Right q (unary (n-1)) z := by
 obtain ⟨x,j,b,g,l,r⟩ := stages a n p q i hi
 obtain ⟨z,⟨k,d⟩,s⟩ := swap (Split134.instr consume) x (init n q)
 exact ⟨x,z,j+k,by omega,Preserve.timed g d,⟨fun v => (ht _ _ v).thenGo (l v),passR (Preserve.hv _ _) r⟩,s⟩
theorem finish (a : Bits) (n : Nat) (p q : Term) :
 ∃ z j, 537+12*(RestoreLog.val a+2) ≤ j ∧ Pre j (seed a n p q) p (t z) ∧
   Split134.State p p (decs a (RestoreLog.val a+1)) z := by
 obtain ⟨x,z,j,b,g,l,_⟩ := reads a n p q _ (Nat.le_refl _)
 obtain ⟨w,k,d,e,f⟩ := Split134.commit consume l
 have h : bit (decs a (RestoreLog.val a+1)) = true := by simp [bit,balance]
 rw [Split134.dest,h] at e f
 rw [RestoreLog.next,h] at f
 exact ⟨w,j+k,by omega,Preserve.timed g e,by simpa [consume] using f⟩
#print axioms reads
#print axioms balance
#print axioms finish
theorem closedSeed (a : Bits) (n : Nat) : Closed (seed a n S S) := by
 have b : Closed (o ⬝ plain (proc consume) (cells (data a) (cap (proc consume) S))) :=
   RestoreLog.closed consume a
 have c : Closed (cells (data a) (cap S S)) := by
   have general (l : Wd) (p q : Term) (h : Closed (cells l p)) (k : Closed q) :
       Closed (cells l q) := by
     induction l with
     | nil => exact k
     | cons g l ih => exact ⟨h.1,h.2.1,h.2.2.1,ih h.2.2.2⟩
   exact general _ _ _ b.2.2.2 (by simp [cap,d,s,t,Head45.w,Closed])
 have cy : Closed (src n S) := by
   induction n with
   | zero => simp [src,unary,cells,cell,delta,t,Closed,a0,op,make,cmd,b.1]
   | succ n ih =>
     change Closed (cell b0 (cell a0 (src n S)))
     have cb : Closed b0 := Rank.cleanOp B (by simp)
     have ca : Closed a0 := Rank.cleanOp A (by simp)
     exact ⟨⟨True.intro,True.intro,True.intro,cb⟩,⟨True.intro,True.intro⟩,True.intro,
       ⟨True.intro,True.intro,True.intro,ca⟩,⟨True.intro,True.intro⟩,True.intro,ih⟩
 have cp : Closed g0 := Rank.cleanOp C (by simp)
 have cw : Closed (writer 1 true) := (Split134.pureInstr Split134.raise).2
 have cf := (Split134.pureInstr consume).1
 change Closed (writer 1 true ⬝ plain (leftPort (src n S) consume) (cells (data a) (cap S S)))
 exact ⟨cw,⟨⟨True.intro,True.intro⟩,True.intro,by
   simp [leftPort,enter,install,Closed,cf,cp,s,t,cy]⟩,⟨True.intro,True.intro⟩,c⟩
#print axioms closedSeed
def anchor (x : Term) := Cross139.link (Cross139.ask (t x)) S
def replay (y : Term) := install g0 [S ⬝ n0,Head45.w,s S,s y]
def top : Nat → Term
 | 0 => a0
 | _+1 => b0
theorem reread (x : Term) (h : Right q (unary n) y) :
 ∃ z, Right q (unary (n-1)) z ∧ Go (replay y ⬝ t x) z (s z) ∧
   ∃ w, Go (z ⬝ s z) (top (n-1)) w := by
 let v := Cross139.link (anchor x) y
 have b := Cross139.into (anchor x) y
 have f := act (i:=C) (w:=[]) (show Go (replay y ⬝ t x) g0 v from
   ⟨8,fun _ => ⟨_,rfl⟩⟩) (show Left (anchor x) [] v from b.1) (passR b.2 h)
 obtain ⟨z,g,l,r⟩ := take f
 have k : Next z (anchor x) := l
 refine ⟨z,r,(g.thenGo (k z)).thenGo ⟨23,fun _ => ⟨_,rfl⟩⟩,?_⟩
 generalize n-1 = i at r ⊢
 cases i with
 | zero =>
   obtain ⟨a,j,_⟩ := r
   exact ⟨view a (s z),(j.rs z).thenGo ⟨3,fun _ => ⟨_,rfl⟩⟩⟩
 | succ i =>
   obtain ⟨a,j,_⟩ := r
   exact ⟨view a (s z),(j.rs z).thenGo ⟨3,fun _ => ⟨_,rfl⟩⟩⟩
theorem pending (x z : Term) (l : List Term) :
 ∃ r, run 23 (spine (anchor x ⬝ t z) l) =
   some (spine z (s z :: (t x ⬝ t z) :: r)) := ⟨_,rfl⟩
#print axioms pending
#print axioms reread
end Shuttle140
