import Shuttle140
namespace Shadow141
open Head45 Head45.Term Return47 Routes60 Dir Bank49 Indexed Grove DoubleLog RestoreLog
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
variable {u p q x y : Term} {l r : Wd} {n : Nat}
theorem reflect {i : Dir} (g : Go u x (s x)) (h : Via x (cell (op i []) y))
 (fl : Left p l y) (fr : Right q r y) : At u p q i l (op i [] :: r) := by
 have a := (g.thenGo (h.rs x)).thenGo (show Go (cell (op i []) y ⬝ s x) (op i []) (view y (s x)) from
    ⟨3,fun _ => ⟨_,rfl⟩⟩)
 exact act (i:=i) (w:=[]) a (passL (fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩) fl)
    (passR (show Via (view y (s x)) x from
      ⟨fun _ => ⟨8,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨7,fun _ => ⟨_,rfl⟩⟩,
       fun _ => ⟨6,fun _ => ⟨_,rfl⟩⟩⟩) ⟨y,h,fr⟩)
theorem rawL (l : Wd) (p : Term) : Left p l (cells l p) := by
 simpa using pushL l (show Left p [] p from fun v => ⟨0,fun j => ⟨j,rfl⟩⟩)
theorem rawR (l : Wd) (p : Term) : Right p l (cells l p) := by
 simpa using pushR l (show Right p [] p from ident _)
open Shuttle140 in
theorem burn (n : Nat) (h : At u p q A (unary n) (unary n)) : At u p q A [] [a0] := by
 induction n with
 | zero => exact la h
 | succ n ih => exact ih (la (ra (rb (lb h))))
open Shuttle140 in
theorem shadow (n : Nat) (g : Go u x (s x)) (h : Via x (src n q)) :
 At u q q A [] [a0] := by
 cases n with
 | zero => exact reflect (i:=A) g h (rawL [] q) (rawR [] q)
 | succ n =>
   have b := reflect (i:=B) g h (rawL (a0 :: unary n) q) (rawR (a0 :: unary n) q)
   exact burn n (la (ra (rb b)))
#print axioms shadow
def walk := perm b0
def base (h x : Term) := plain walk (cell h (Cross139.fresh x))
def loadY (h : Term) (n : Nat) :=
 install (make (Indexed.os (n+1)) (install (Shuttle140.anchor S) [T]))
  [S ⬝ f0,S,T,delta h,T,t (S ⬝ walk)]
theorem setup (h x : Term) (n : Nat) :
 Go (loadY h n ⬝ t x) (Shuttle140.anchor S) (t (cells (Indexed.os (n+1)) (base h x))) := by
 let f := install (Shuttle140.anchor S) [T]
 have a : Go (loadY h n ⬝ t x) (make (Indexed.os (n+1)) f) (base h x) :=
   ⟨12,fun _ => ⟨_,rfl⟩⟩
 exact (a.thenGo (fold _ _ _)).thenGo ⟨2,fun _ => ⟨_,rfl⟩⟩
theorem copyA (n : Nat) (g : Go u x (s x)) (h : Via x (cells (Indexed.os (n+1)) q)) :
 At u q q A [] (Indexed.os (n+1)) := by
 have b := reflect (i:=A) g h (rawL (Indexed.os n) q) (rawR (Indexed.os n) q)
 suffices ∀ k, At u q q A (Indexed.os k) (Indexed.os (n+1)) → At u q q A [] (Indexed.os (n+1)) from
    this n b
 intro k a
 induction k with
 | zero => exact a
 | succ k ih => exact ih (la a)
def Ready (h x : Term) (n : Nat) (z : Term) :=
 Next z walk ∧ Right (base h x) (Indexed.os n) z
theorem boot (h x : Term) (n : Nat) :
 ∃ z, Go (loadY h n ⬝ t x) walk (t z) ∧ Ready h x (n+1) z := by
 let y := cells (Indexed.os (n+1)) (base h x)
 have g : Go (loadY h n ⬝ t x) y (s y) := (setup h x n).thenGo ⟨23,fun _ => ⟨_,rfl⟩⟩
 obtain ⟨z,k,l,r⟩ := copyA n g (ident y)
 have left : Next z walk := fun i =>
    (show Next z (base h x) from l) i |>.thenGo (plainT walk _ i)
 exact ⟨z,k.thenGo (left z),left,r⟩
#print axioms boot
variable {h z : Term}
theorem invoke (b : Ready h x n z) :
 ∃ v, Pre 3 (walk ⬝ t z) b0 v ∧ Ready h x n v := by
 exact ⟨relay z,fun _ => ⟨_,rfl⟩,
   fun i => (show Go (relay z ⬝ t i) z (t i) from ⟨11,fun _ => ⟨_,rfl⟩⟩).thenGo (b.1 i),
   passR (show Via (relay z) z from ⟨fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩,
     fun _ => ⟨10,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩⟩) b.2⟩
theorem debit (b : Ready h x (n+1) z) :
 ∃ v k, 3 ≤ k ∧ Pre k (walk ⬝ t z) walk (t v) ∧ Ready h x n v := by
 obtain ⟨j,f,l,r⟩ := invoke b
 have a := act (i:=B) (w:=[]) (show Go (b0 ⬝ j) b0 j from ⟨0,fun _ => ⟨_,rfl⟩⟩)
   (show Left walk [] j from l) r
 obtain ⟨v,g,p,q⟩ := ra a
 obtain ⟨m,e⟩ := g.thenGo ((show Next v walk from p) v)
 exact ⟨v,3+m,by omega,Preserve.timed f e,p,q⟩
theorem resume (b : Ready h x 0 z) :
 ∃ v, Go (walk ⬝ t z) h v ∧ Via v x ∧ Next v walk := by
 obtain ⟨j,f,l,r⟩ := invoke b
 have d := (show Via j (base h x) from r).chain (plainVia _ _)
 have k : Go (walk ⬝ t z) j (Head45.d j) := (show Go (walk ⬝ t z) b0 j from ⟨3,f⟩).thenGo
   ⟨25,fun _ => ⟨_,rfl⟩⟩
 let w := view (Cross139.fresh x) (Head45.d j)
 have v : Via w (Cross139.fresh x) := ⟨fun _ => ⟨18,fun _ => ⟨_,rfl⟩⟩,
    fun _ => ⟨17,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨16,fun _ => ⟨_,rfl⟩⟩⟩
 exact ⟨w,(k.thenGo (d.rd j)).thenGo ⟨3,fun _ => ⟨_,rfl⟩⟩,v.chain (Cross139.freshVia _),
   fun i => (vd _ _ i).thenGo (l i)⟩
#print axioms debit
#print axioms resume
theorem drain (h x : Term) (n i : Nat) (hi : i ≤ n+1) :
 ∃ z j, 3*i ≤ j ∧ Pre j (loadY h n ⬝ t x) walk (t z) ∧ Ready h x (n+1-i) z := by
 induction i with
 | zero =>
   obtain ⟨z,⟨j,g⟩,r⟩ := boot h x n
   exact ⟨z,j,by simp,g,r⟩
 | succ i ih =>
   obtain ⟨z,j,b,g,r⟩ := ih (by omega)
   rw [show n+1-i = n+1-(i+1)+1 by omega] at r
   obtain ⟨v,k,c,f,e⟩ := debit r
   exact ⟨v,j+k,by omega,Preserve.timed g f,e⟩
theorem proceed (h x : Term) (n : Nat) :
 ∃ v j, 3*(n+1) ≤ j ∧ Pre j (loadY h n ⬝ t x) h v ∧ Via v x := by
 obtain ⟨z,k,b,g,r⟩ := drain h x n _ (Nat.le_refl _)
 rw [Nat.sub_self] at r
 obtain ⟨v,⟨m,e⟩,f,_⟩ := resume r
 exact ⟨v,k+m,by omega,Preserve.timed g e,f⟩
def hand := install (Split134.instr Split134.flip) [T,t (S ⬝ Split134.reset)]
def cycle (n : Nat) := loadY hand n
open Split134
variable {a : Bits} {m b : Nat}
def refill (m n : Nat) := stack raise m (cycle n)
def seed2 (m n : Nat) := Routes60.seed reset (cap (refill m n) S) [] (data [])
theorem restart (r : Right (cap p S) (data a) x) (n : Nat) :
 ∃ v k, 3*(n+1)+4 ≤ k ∧ Pre k (cycle n ⬝ t x) (instr flip) v ∧ State reset p a v := by
 obtain ⟨y,j,c,g,via⟩ := proceed hand x n
 exact ⟨plain reset y,j+4,by omega,Preserve.timed g
   (show Pre 4 (hand ⬝ y) (instr flip) (plain reset y) from
     fun _ => ⟨_,rfl⟩),fun _ => plainT _ _ _,passR ((plainVia reset _).chain via) r⟩
theorem launch (h : Value u reset (refill m n) 0 b) :
 Value u (cycle n) (refill m n) (m+1) (b+15+15*m) := by
 have w := zero h
 have k := rise (q:=cycle n) m 0 0 (by simpa [refill] using w :
    Value u (stack raise (0+m) (cycle n)) (refill m n) (0+1) (b+15))
 simpa [Split134.stack] using k
theorem land (h : Value u (cycle n) p (m+1) b) :
 Value u reset p m (b+3*(n+1)+16) := by
 obtain ⟨a,h,i,x,l,e,v⟩ := h
 obtain ⟨y,j,c,g,r⟩ := restart v.2 n
 obtain ⟨z,k,d,f,t1⟩ := commit flip r
 have nz : bit a = false := by simp [bit,h]
 rw [dest,nz] at f t1
 refine ⟨RestoreLog.next flip a,?_,i+(j+k),z,by omega,Preserve.timed e (Preserve.timed g f),t1⟩
 simp [RestoreLog.factor,RestoreLog.update,h,Split134.flip,change]
def cost (m n : Nat) := 31+30*m+3*(n+1)
theorem forever (m n j : Nat) :
 Value (seed2 m n) reset (refill m n) 0 (cost m n*j) := by
 induction j with
 | zero =>
   obtain ⟨x,g,k,r⟩ := start reset (cap (refill m n) S) [] (data [])
   obtain ⟨i,e⟩ := g.thenGo (k x)
   exact ⟨[],rfl,i,x,by simp,e,k,r⟩
 | succ j ih =>
   have h := fall m 0 (by simpa using land (launch ih) :
      Value (seed2 m n) reset (refill m n) (0+m) (cost m n*j+15+15*m+3*(n+1)+16))
   rw [Nat.mul_succ]
   rw [show cost m n*j+cost m n = cost m n*j+15+15*m+3*(n+1)+16+15*m by unfold cost; omega]
   exact h
#print axioms forever
theorem joinRight (b : Right q l z) (g : Right p r q) : Right p (l ++ r) z := by
 induction l generalizing z with
 | nil => exact passR b g
 | cons j l ih =>
   obtain ⟨v,f,k⟩ := b
   exact ⟨v,f,ih k⟩
theorem snapshot (m n j i : Nat) (hi : i ≤ n+1) :
 ∃ a z k, RestoreLog.val a = m+1 ∧ cost m n*j+15+15*m+3*i ≤ k ∧
 Pre k (seed2 m n) walk (t z) ∧ Next z walk ∧
 Right (cap (refill m n) S) (Indexed.os (n+1-i) ++ hand :: data a) z := by
 obtain ⟨a,e,l,x,c,f,b⟩ := launch (forever m n j)
 obtain ⟨z,k,d,g,u,r⟩ := drain hand x n i hi
 refine ⟨a,z,l+k,e,by omega,Preserve.timed f g,u,joinRight r ?_⟩
 exact ⟨Cross139.fresh x,plainVia _ _,passR (Cross139.freshVia _) b.2⟩
theorem pureCycle (n : Nat) : Closed (cycle n) := by
 have b : Closed b0 := Rank.cleanOp B (by simp)
 have hh : Closed hand := by
   simp [hand,install,Closed,t,T,pureReset,(pureInstr Split134.flip).1]
 have k : Closed (install (Shuttle140.anchor S) [T]) := by
   simp [Shuttle140.anchor,Cross139.link,Cross139.ask,s,t,T,Head45.w,n0,install,Closed]
 have j := Rank.cleanMake k (Rank.clOs (n+1))
 simp only [install,T] at j; simp [cycle,loadY,install,Closed,walk,perm,delta,b,f0,T,t,hh,j]
theorem pureSeed (m n : Nat) : Closed (seed2 m n) := by
 have hp := pureStack raise m (cycle n) (pureCycle n)
 have cp : Closed RestoreLog.P := Rank.cleanOp A (Rank.clOs _)
 change Closed (o ⬝ plain reset (cell a0 (cell RestoreLog.P (cap (stack raise m (cycle n)) S))))
 simp [o,plain,cell,cap,d,s,t,delta,Closed,f0,Head45.w,pureReset,Rank.clO,cp,hp]
#print axioms snapshot
#print axioms pureSeed
def addTail (r : Wd) (v : Term × Wd) := (v.1,v.2 ++ r)
theorem spineTail (r l : Wd) (x : Term) :
 spine x (l ++ r) = addTail r (spine x l) := by
 induction x generalizing l with
 | S | atom => rfl
 | ap a b ih _ => exact ih (b::l)
theorem tailRun (r : Wd) (k : Nat) (v w : Term × Wd) (h : run k v = some w) :
 run k (addTail r v) = some (addTail r w) := by
 induction k generalizing v with
 | zero => simp [Head45.run] at h; rw [h]; rfl
 | succ k ih =>
   rcases v with ⟨a,l⟩
   cases a with
   | ap | atom => simp [Head45.run] at h
   | S =>
     match l with
     | [] | [_] | [_,_] => simp [Head45.run] at h
     | f::g::y::xs =>
       change run k (spine f ((y::(g ⬝ y)::xs) ++ r)) = _
       rw [spineTail]
       exact ih _ h
open Shuttle140 in
theorem passive (x z q : Term) (n : Nat) (hz : Via z (src n q)) :
 ∃ k y w, Right q [a0] y ∧ ∀ l, ∃ r, run (23+k) (spine (anchor x ⬝ t z) l) =
   some (spine q (t y :: (w ++ (t x ⬝ t z)::r))) := by
 obtain ⟨y,g,b,d⟩ := shadow n (show Go (z ⬝ s z) z (s z) from ⟨0,fun _ => ⟨_,rfl⟩⟩) hz
 obtain ⟨k,e⟩ := g.thenGo ((show Next y q from b) y)
 obtain ⟨w,j⟩ := e []
 refine ⟨k,y,w,d,?_⟩
 intro l
 obtain ⟨r,h⟩ := pending x z l
 refine ⟨r,?_⟩
 rw [Return47.seq,h,Option.bind_some]
 have v := tailRun ((t x ⬝ t z)::r) k _ _ j
 rw [← spineTail,← spineTail] at v
 exact v
#print axioms passive
open Shuttle140 in
theorem origin (x q : Term) (n : Nat) :
 ∃ z, Go (replay (src n q) ⬝ t x) (anchor x) (t z) ∧ Via z (src (n-1) q) := by
 let y := src n q
 let v := Cross139.link (anchor x) y
 have b := Cross139.into (anchor x) y
 have f := act (i:=C) (w:=[]) (show Go (replay y ⬝ t x) g0 v from
   ⟨8,fun _ => ⟨_,rfl⟩⟩) (show Left (anchor x) [] v from b.1)
     (show Right y [] v from b.2)
 have a : At (replay y ⬝ t x) (anchor x) (src (n-1) q) A [] [] := by
   cases n with
   | zero =>
     obtain ⟨w,g,l,r⟩ := f
     have vr : Via w (cell a0 q) := r
     have k : Via (view q (e w)) w :=
       ⟨fun _ => ⟨15,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨13,fun _ => ⟨_,rfl⟩⟩,
         fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩⟩
     have m : Go (cell a0 q ⬝ e w) a0 (view q (e w)) := ⟨3,fun _ => ⟨_,rfl⟩⟩
     exact act (i:=A) (w:=[]) (r:=[]) (l:=[]) ((g.thenGo (vr.re w)).thenGo m)
       (passL (fun _ => ⟨6,fun _ => ⟨_,rfl⟩⟩) l) (k.chain vr)
   | succ i =>
     obtain ⟨w,g,l,r⟩ := f
     have d : Right (src i q) [b0,a0] w :=
       ⟨cell a0 (src i q),r,src i q,ident _,ident _⟩
     exact ra (rb (cb (u:=replay y ⬝ t x) (p:=anchor x) (l:=[]) ⟨w,g,l,d⟩))
 obtain ⟨z,g,l,r⟩ := a
 exact ⟨z,g.thenGo ((show Next z (anchor x) from l) z),r⟩
#print axioms origin
end Shadow141
