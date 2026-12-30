import Duo
namespace Carry
open Head45 Head45.Term Return47 Routes60 Dir Reflection Multi Branch
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
variable {u p q x y : Term} {l r : Wd}
def tag (b : Bool) (x : Term) := if b then t x else s x
def dec (b : Bool) := if b then f0 else n0
def box (b : Bool) (x : Term) := dec b ⬝ tag b x
def fork (b : Bool) (yes no : Term) :=
  install (plain (install yes [f0]) (install no [n0])) (if b then [T] else [T,S])
theorem seven (b : Bool) (yes no x : Term) :
    Pre 7 (plain yes no ⬝ tag b x) (if b then yes else no) (tag b x) := by
  cases b <;> exact fun _ => ⟨_,rfl⟩
theorem enter (b : Bool) (yes no x : Term) :
    Pre (if b then 11 else 13) (fork b yes no ⬝ x) (if b then yes else no) (box b x) := by
  cases b <;> exact fun _ => ⟨_,rfl⟩
theorem keepL (b : Bool) (x : Term) : Next (box b x) x := by
  cases b
  · exact fun _ => ⟨20,fun _ => ⟨_,rfl⟩⟩
  · exact fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩
theorem keepR (b : Bool) (x : Term) : Via (box b x) x := by
  cases b
  · exact ⟨fun _ => ⟨20,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨18,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨16,fun _ => ⟨_,rfl⟩⟩⟩
  · exact ⟨fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨8,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨7,fun _ => ⟨_,rfl⟩⟩⟩
theorem choose (b : Bool) (yes no : Term)
    (a : At u p q A (fork b yes no::l) r) :
    ∃ z, Go u (if b then yes else no) z ∧ Left p l z ∧ Right q r z := by
  obtain ⟨x,g,⟨y,h,f⟩,k⟩ := a
  let z := view y (t x)
  have j : Go (cell (fork b yes no) y ⬝ t x) (fork b yes no) z := ⟨3,fun _ => ⟨_,rfl⟩⟩
  exact ⟨box b z,((g.thenGo (h x)).thenGo j).thenGo ⟨_,enter b yes no z⟩,
    passL (keepL b z) (passL (Bank49.vt y x) f),
    passR (keepR b z) (passR (viewVia y x) k)⟩
theorem chooseRight (b : Bool) (yes no : Term)
    (a : At u p q B l (fork b yes no::r)) :
    ∃ z, Go u (if b then yes else no) z ∧ Left p l z ∧ Right q r z := by
  obtain ⟨x,g,k,⟨y,h,f⟩⟩ := a
  let z := view y (d x)
  have j : Go (cell (fork b yes no) y ⬝ d x) (fork b yes no) z := ⟨3,fun _ => ⟨_,rfl⟩⟩
  have v : Via z y := ⟨fun _ => ⟨18,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨17,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨16,fun _ => ⟨_,rfl⟩⟩⟩
  exact ⟨box b z,((g.thenGo (h.rd x)).thenGo j).thenGo ⟨_,enter b yes no z⟩,
    passL (keepL b z) (passL (Bank49.vd y x) k),passR (keepR b z) (passR v f)⟩
#print axioms choose
#print axioms chooseRight
open Indexed
def job (b : Bool) (w : Bits) := fork b (Relay.post (Grove.cellsOf w)) a0
theorem frame (w : Bits) : Branch.L (Grove.cellsOf w) = Spool.body w :=
  Grove.frameVal (.leaf w)
theorem one (b : Bool) (w : Bits) :
    Grove.Flow [job b w] (Spool.body (if b then w else [])) := by
  let v := Grove.cellsOf w
  refine ⟨if b then [Cascade.raw v] else [],?_,?_⟩
  · intro u p q l r h
    obtain ⟨z,g,fl,fr⟩ := choose b (Relay.post v) a0 h
    cases b
    · exact act (i:=A) (w:=[]) g fl fr
    · have t := act (i:=A) (w:=Indexed.os (v.length+1) ++ [Cascade.raw v]) g fl fr
      simp only [List.append_assoc] at t
      exact Relay.spend v (ra (Cascade.clear v (left (i:=B) (w:=Branch.L v) (zerosL (v.length+1) t))))
  · intro u p q l r h
    cases b
    · exact h
    · simp only [↓reduceIte,← frame]
      exact Cascade.onceB v h
def jobs (k : Nat) (a : Nat → Bits) : Nat → Bits → Wd
 | _,[] => []
 | i,b::w => job b (a i) :: jobs k a ((i+1)%k) w
variable (k : Nat) (a : Nat → Bits) (i : Nat) (w s z : Bits)
theorem flow : Grove.Flow (jobs k a i w) (Spool.body (Phase.out k a i w)) := by
  induction w generalizing i with
  | nil => exact ⟨[],fun h => h,fun h => h⟩
  | cons b w ih =>
    rw [jobs,Phase.out,Spool.cat]
    exact Grove.flowCat (one b (a i)) (ih _)
def copy (v : Bits) := Relay.post (Grove.cellsOf v)
theorem retain : Grove.Flow [copy s] (Spool.body s) := by
  rw [← frame]
  exact ⟨[Cascade.raw (Grove.cellsOf s)],fun h => Relay.write _ h,fun h => Cascade.onceB _ h⟩
def source := Routes60.seed (flag 1) (flag 0)
  (([copy s] ++ jobs k a i w) ++ b0::L (data [])) (a0 :: Spool.query z)
theorem ready : At (source k a i w s z) (flag 1) (flag 0) A
    (L (data (s ++ Phase.out k a i w))) (Spool.query z) := by
  have t := Grove.tick (Grove.flowCat (retain s) (flow k a i w))
    (u:=source k a i w s z) (p:=flag 1) (q:=flag 0)
    (l:=L (data [])) (r:=Spool.query z) (start _ _ _ _)
  rw [← Spool.cat,Spool.frameCat,List.append_nil] at t
  exact t
theorem head (r : W) :
    Hit Steps (target (if (s ++ Phase.out k a i w) = z then 1 else 0)) (plug (source k a i w s z) r) := by
  have a := ready k a i w s z
  split <;> rename_i h
  · rw [h] at a
    obtain ⟨x,⟨_,g⟩,_⟩ := Branch.equal (k:=(data z).length) (data z) a
    obtain ⟨l,v⟩ := g r
    have j := sound v
    rw [treeSp,treeSp] at j
    exact ⟨t x::l,j⟩
  · obtain ⟨x,⟨_,g⟩,_⟩ := Branch.different _ z h (Nat.le_refl _) a
    obtain ⟨l,v⟩ := g r
    have j := sound v
    rw [treeSp,treeSp] at j
    exact ⟨Head45.d x::l,j⟩
theorem output (r : W) :
    Hit Serial (target 1) (plug (source k a i w s z) r) ↔ (s ++ Phase.out k a i w) = z := by
  have t := head k a i w s z r
  rw [serialHit (rigid 1)]
  constructor
  · intro h
    have f := unique ((reflectHit (rigid _)).mpr h) ((reflectHit (rigid _)).mpr t)
    split at f
    · assumption
    · contradiction
  · intro h
    simp only [h, ↓reduceIte] at t
    exact t
theorem fifo (hi : i < k) (r : W) :
    Hit Serial (target 1) (plug (source k a i w s z) r) ↔
    (Cursor.run (Strict.source a k) w.length (i,w++s)).2 = z := by
  rw [output,Phase.turn k a i hi w s]
def datum (j : Nat) := List.replicate j true ++ [false]
theorem parse (i j : Nat) (x y : Bits) :
    datum i ++ x = datum j ++ y ↔ i=j ∧ x=y := by
  induction i generalizing j with
  | zero => cases j <;> simp [datum,List.replicate_succ]
  | succ i ih =>
    cases j with
    | zero => simp [datum,List.replicate_succ]
    | succ j => simpa [datum,List.replicate_succ] using ih j
theorem decode (x y : List Nat) : x.flatMap datum = y.flatMap datum ↔ x=y := by
  induction x generalizing y with
  | nil => cases y <;> simp [datum]
  | cons i x ih =>
    cases y with
    | nil => simp [datum]
    | cons j y => simp only [List.flatMap_cons,parse,ih,List.cons.injEq]
def serial (v : Active.State) := datum v.1 ++ v.2.flatMap datum
theorem faithful (x y : Active.State) : serial x = serial y ↔ x=y := by
  cases x; cases y; simp [serial,parse,decode]
def table (j : Nat) := if (a j).isEmpty then [] else datum j
theorem emit : Phase.out k (table a) i w = (Active.labels k a i w).flatMap datum := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    cases b <;> cases h : (a i).isEmpty <;> simp [Phase.out,Active.labels,Active.keep,table,h,ih]
def compressed (h : Nat) (tail : List Nat) (v : Active.State) :=
  source k (table a) i (a h) (datum (Phase.next k i (a h).length) ++ tail.flatMap datum) (serial v)
theorem transition (h : Nat) (tail : List Nat) (v : Active.State) (r : W) :
    Hit Serial (target 1) (plug (compressed k a i h tail v) r) ↔
    Active.step k a (i,h::tail) = v := by
  unfold compressed
  rw [output,emit,← faithful]
  simp [serial,Active.step]
open Rank in
theorem closed : Closed (source k a i w s z) := by
  have ll (v : Bits) : Clean (L v) := by
    induction v with
    | nil => exact clNil
    | cons b v ih =>
      change Clean (ask b ++ L v)
      cases b <;> simp [ask,ih]

  have pc (v : Bits) : Closed (copy v) := by
    have j : Closed (Cascade.raw (Grove.cellsOf v)) := cleanOp B (ll _)
    exact cleanOp A (by simp [j])
  have jc (b : Bool) (v : Bits) : Closed (job b v) := by
    change Closed (fork b (copy v) a0)
    cases b <;> simp [fork,install,plain,t,T,f0,n0,Closed,pc]
  have js : Clean (jobs k a i w) := by
    induction w generalizing i <;> simp [jobs, *]
  have rr (k : Nat) (v : Bits) : Clean (Branch.R k v) := by
    induction v with
    | nil => exact clNil
    | cons b v ih =>
      have t : Closed (loan k) := cleanOp B (clLs _)
      change Clean (slot k b ++ Branch.R k v)
      cases b <;> simp [slot,t,ih]
  have m (v : Wd) (x : Term) (hx : Closed x) (h : Clean v) : Closed (cells v x) := by
    induction v with
    | nil => exact hx
    | cons b v ih =>
      rw [clCons] at h
      simp [cells,cell,delta,t,Closed,h.1,ih h.2]

  have ca := m (copy s :: (jobs k a i w ++ b0::L (data []))) (flag 1)
    (by trivial) (by simp [pc,js,ll])
  have cb := m (a0 :: Spool.query z) (flag 0) (by trivial) (by simp [Spool.query,rr])
  simp [source,Routes60.seed,plain,t,o,f0,Closed,ca,cb]
#print axioms closed
#print axioms transition
#print axioms fifo
end Carry

namespace Dispatch
open Head45 Head45.Term Return47 Routes60 Reflection Multi Branch Carry
abbrev Key := Nat × Nat
def block (k : Nat) (a : Nat → Bits) (x : Key) :=
  (Active.labels k a x.1 (a x.2)).flatMap datum ++ datum (Phase.next k x.1 (a x.2).length)
def rom (k : Nat) (a : Nat → Bits) (n : Nat) :=
  block k a (n/k,n%k)
def mask (n : Nat) (ids : List Nat) := ids.map (fun m => decide (n=m))
theorem scan (k : Nat) (a : Nat → Bits) (n i : Nat) (ids : List Nat)
    (hi : ids = List.range' i ids.length) (bound : i + ids.length ≤ k*k) :
    Phase.out (k*k) (rom k a) i (mask n ids) =
    if n ∈ ids then rom k a n else [] := by
  induction ids generalizing i with
  | nil => simp [mask,Phase.out]
  | cons m ids ih =>
    simp only [List.length_cons,List.range'_succ,List.cons.injEq] at hi
    obtain ⟨rfl,h⟩ := hi
    simp only [List.length_cons] at bound
    rw [mask,List.map_cons,Phase.out]
    change (if decide (n=m) then rom k a m else []) ++
      Phase.out _ _ _ (mask n ids) = _
    cases ids with
    | nil => by_cases e : n=m <;> simp [mask,Phase.out,e]
    | cons j ys =>
      have lt : m+1 < k*k := by simp only [List.length_cons] at bound; omega
      rw [Nat.mod_eq_of_lt lt,ih _ h (by omega)]
      by_cases e : n = m
      · subst n
        have miss : m ∉ j::ys := by rw [h]; simp [List.mem_range']; intros; omega
        simp [miss]
      · simp [e]
def code (v : Active.State) := v.2.flatMap datum ++ datum v.1
theorem inj (x y : Active.State) : code x = code y ↔ x=y := by
  have eq (s : List Nat) (j : Nat) : s.flatMap datum ++ datum j = (s++[j]).flatMap datum := by simp
  obtain ⟨i,s⟩ := x
  obtain ⟨j,t⟩ := y
  simp only [code,eq,decode,Prod.mk.injEq]
  constructor
  · intro h
    have r := congrArg List.reverse h
    simp at r
    exact ⟨r.1,by simpa using congrArg List.reverse r.2⟩
  · rintro ⟨rfl,rfl⟩; rfl
def machine (k : Nat) (a : Nat → Bits) (i h : Nat) (tail : List Nat) (v : Active.State) :=
  source (k*k) (rom k a) 0 (mask (i*k+h) (List.range' 0 (k*k))) (tail.flatMap datum) (code v)
def tape (k : Nat) (a : Nat → Bits) (i h : Nat) (tail : List Nat) :=
  [copy (tail.flatMap datum)] ++ jobs (k*k) (rom k a) 0 (mask (i*k+h) (List.range' 0 (k*k)))
theorem lookup (k : Nat) (a : Nat → Bits) (i h : Nat) (hi : i<k) (hh : h<k) :
    Phase.out (k*k) (rom k a) 0 (mask (i*k+h) (List.range' 0 (k*k))) = block k a (i,h) := by
  have pos : 0<k := by omega
  have lt : i*k+h < k*k := calc
    _ < (i+1)*k := by rw [Nat.succ_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ hi
  have div : (i*k+h)/k = i := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt hh,Nat.zero_add]
  have rem : (i*k+h)%k = h := by rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hh]
  rw [scan _ _ _ _ _ (by simp) (by simp),ite_eq_left (by simp [List.mem_range',lt])]
  simp [rom,div,rem]
theorem run (k : Nat) (a : Nat → Bits) (i h : Nat) (hi : i<k) (hh : h<k)
    (tail : List Nat) :
    Grove.Flow (tape k a i h tail) (Spool.body (code (Active.step k a (i,h::tail)))) := by
  have f := Grove.flowCat (retain (tail.flatMap datum))
    (flow (k*k) (rom k a) 0 (mask (i*k+h) (List.range' 0 (k*k))))
  rw [← Spool.cat,lookup k a i h hi hh] at f
  simpa [tape,block,code,Active.step] using f
#print axioms run
theorem correct (k : Nat) (a : Nat → Bits) (i h : Nat) (hi : i<k) (hh : h<k)
    (tail : List Nat) (v : Active.State) (r : W) :
    Hit Serial (target 1) (plug (machine k a i h tail v) r) ↔
    Active.step k a (i,h::tail) = v := by
  unfold machine
  rw [Carry.output,lookup k a i h hi hh,← inj]
  simp [block,code,Active.step]
#print axioms correct
end Dispatch
