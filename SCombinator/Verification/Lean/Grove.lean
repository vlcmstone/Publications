import Batch
namespace Grove
open Head45 Head45.Term Return47 Routes60 Dir Indexed Reflection Multi
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
variable {u p q : Term} {l r x y z w : Wd} {m n d : Nat} {s t : Bits}

def Mirror (m : Nat) (x : Wd) := ∀ {u p q l r},
  At u p q B (ls m ++ l) (x ++ r) → At u p q B l r
def Flow (x y : Wd) := ∃ tape : Wd,
  (∀ {u p q l r}, At u p q A (x ++ l) r → At u p q A l (tape ++ r)) ∧
  (∀ {u p q l r}, At u p q B l (tape ++ r) → At u p q B (y ++ l) r)
theorem mirrorCat (a : Mirror m x) (b : Mirror n y) : Mirror (m+n) (x++y) := by
  intro u p q l r h
  rw [ls,addLs,List.append_assoc,List.append_assoc] at h
  exact b (a h)
theorem flowCat (a : Flow x y) (b : Flow z w) : Flow (x++z) (y++w) := by
  obtain ⟨i,f,g⟩ := a
  obtain ⟨j,h,k⟩ := b
  refine ⟨j++i,?_,?_⟩
  · intro u p q l r e
    rw [List.append_assoc] at e ⊢
    exact h (f e)
  · intro u p q l r e
    rw [List.append_assoc] at e ⊢
    exact g (k e)
inductive Level : Nat → Wd → Bits → Prop
 | base (s : Bits) : Level 0 (Branch.L s) s
 | next {d : Nat} {x y : Wd} {s : Bits} : Flow x y → Level d y s → Level (d+1) x s
theorem cat (a : Level d x s) (b : Level d y t) : Level d (x++y) (s++t) := by
  induction a generalizing y with
  | base s =>
    cases b
    simpa [Branch.L] using Level.base (s++t)
  | next f _ ih =>
    cases b with
    | next g h => exact .next (flowCat f g) (ih h)
theorem tick (f : Flow x y) (a : At u p q A (x ++ b0::l) (a0::r)) :
    At u p q A (y ++ l) r := by
  obtain ⟨_,send,back⟩ := f
  exact ra (back (lb (send a)))
theorem run (h : Level d x s)
    (a : At u p q A (x ++ (ls d ++ l)) (Indexed.os d ++ r)) :
    At u p q A (Branch.L s ++ l) r := by
  induction h with
  | base => exact a
  | next f _ ih => exact ih (tick f a)
theorem spend (h : Level d x s)
    (a : At u p q A (x ++ (ls d ++ l)) (Indexed.os (d+s.length) ++ r)) :
    At u p q A l r := by
  rw [Indexed.os,addLs,List.append_assoc] at a
  exact Relay.spend s (run h a)
def mid (m : Nat) (x : Wd) := ls m ++ x
def wire (m : Nat) (x : Wd) := op B (mid m x)
def payload (d m k : Nat) (x : Wd) := Indexed.os (k+1) ++ wire m x :: ls d
def sender (d m k : Nat) (x : Wd) := op A (payload d m k x)
def piece (d m k : Nat) (x : Wd) := sender d m k x :: Indexed.os (k+1)
def job (d m k : Nat) (x : Wd) (b : Bool) := piece d m k x ++ Batch.push b
theorem inside (h : Mirror m x)
    (a : At u p q B (mid m x ++ l) (mid m x ++ r)) :
    At u p q B (x ++ l) r := by
  simp only [mid,List.append_assoc] at a
  exact h (drainL m a)
theorem prepare (h : Mirror m x) (e : Level d x s)
    (a : At u p q A (payload d m (d+s.length) x ++ l) (payload d m (d+s.length) x ++ r)) :
    At u p q A l (wire m x :: (ls d ++ r)) := by
  simp only [payload,List.append_assoc,List.cons_append] at a
  exact spend e (ra (inside h (left (i:=B) (w:=mid m x) (zerosL (d+s.length+1) a))))
theorem mirrorPiece (h : Mirror m x) (e : Level d x s) :
    Mirror (d+2) (piece d m (d+s.length) x) := by
  intro u p q l r a
  rw [piece,List.cons_append] at a
  have f := prepare h e (rightStep (i:=A) (w:=payload d m (d+s.length) x) a)
  have g := inside h (rightStep (i:=B) (w:=mid m x) (lb f))
  have j := ra (drainL d g)
  change At u p q A (x ++ (ls (d+1) ++ l)) (Indexed.os (d+s.length) ++ r) at j
  rw [ls,List.replicate_succ',List.append_assoc] at j
  exact lb (spend e j)
def charge (b : Bool) : Nat := if b then 2 else 1
theorem mirrorCtrl (b : Bool) : Mirror (charge b) (Batch.push b) := by
  intro u p q l r a
  cases b
  · exact rb (lb (Signal.markB a))
  · have f := la (rightStep (i:=A) (w:=[a0,g0]) a)
    exact rb (cb (rg (lb (ra (lb (ca (lg f)))))))
def copies {α : Type} (b : Bool) (x : List α) := if b then x++x else x
theorem fire (b : Bool) (h : Mirror m x) (e : Level d x s) :
    Flow (job d m (d+s.length) x b) (copies b x) := by
  refine ⟨Spool.ctrl b :: wire m x :: ls d,?_,?_⟩
  · intro u p q l r a
    simp only [job,piece,List.cons_append,List.append_assoc] at a
    exact Batch.pushCtrl b (zerosL (d+s.length+1)
      (prepare h e (left (i:=A) (w:=payload d m (d+s.length) x) a)))
  · intro u p q l r a
    cases b
    · exact drainL d (inside h (rightStep (i:=B) (w:=mid m x) (rb a)))
    · have f := inside h (retain (i:=B) (w:=mid m x) (rg a))
      simp only [copies,↓reduceIte,List.append_assoc]
      exact drainL d (inside h (rightStep (i:=B) (w:=mid m x) f))
inductive Plan : Nat → Type
 | leaf (s : Bits) : Plan 0
 | pair {i : Nat} (a b : Plan i) : Plan i
 | node {i : Nat} (b : Bool) (a : Plan i) : Plan (i+1)
def val : {i : Nat} → Plan i → Bits
 | _, .leaf s => s
 | _, .pair a b => val a ++ val b
 | _, .node b a => copies b (val a)
def debt : {i : Nat} → Plan i → Nat
 | _, .leaf _ => 0
 | _, .pair a b => debt a + debt b
 | i+1, .node b _ => i+2 + charge b
def width : {i : Nat} → Plan i → Nat
 | _, .leaf s => s.length
 | _, .pair a b => width a + width b
 | _+1, .node b a => if b then width a + width a else width a
theorem widthEq (a : Plan d) : width a = (val a).length := by
  induction a with
  | leaf => rfl
  | pair a b ha hb => simp [width,val,ha,hb]
  | node b a ha => cases b <;> simp [width,val,copies,ha]
def compile : {i : Nat} → Plan i → Wd
 | _, .leaf s => Branch.L s
 | _, .pair a b => compile a ++ compile b
 | i+1, .node b a => job i (debt a) (i+width a) (compile a) b
theorem valid (a : Plan d) : Mirror (debt a) (compile a) ∧ Level d (compile a) (val a) := by
  induction a with
  | leaf s =>
    refine ⟨?_,.base _⟩
    intro u p q l r f
    exact Cascade.clear s f
  | pair a b ha hb => exact ⟨mirrorCat ha.1 hb.1,cat ha.2 hb.2⟩
  | node b a ha =>
    rw [compile,widthEq]
    refine ⟨mirrorCat (mirrorPiece ha.1 ha.2) (mirrorCtrl b),.next (fire b ha.1 ha.2) ?_⟩
    cases b
    · exact ha.2
    · exact cat ha.2 ha.2
theorem execute (a : Plan d)
    (f : At u p q A (compile a ++ (ls d ++ l)) (Indexed.os d ++ r)) :
    At u p q A (Cascade.code (Cascade.cmdBits (val a)) ++ l) r := by
  rw [Cascade.cmdEq]
  exact run (valid a).2 f
def lower : {i : Nat} → Plan (i+1) → Plan i
 | _, .pair a b => .pair (lower a) (lower b)
 | _, .node b a => if b then .pair a a else a
theorem lowers (a : Plan (d+1)) :
    Flow (compile a) (compile (lower a)) ∧ val (lower a) = val a := by
  match a with
  | .pair x y =>
    obtain ⟨f,h⟩ := lowers x
    obtain ⟨g,i⟩ := lowers y
    rw [lower]
    exact ⟨flowCat f g,by simp [val,h,i]⟩
  | .node b a =>
    have t := fire b (valid a).1 (valid a).2
    rw [compile,widthEq]
    rw [lower]
    cases b <;> exact ⟨t,rfl⟩
def cellsOf (s : Bits) := s.flatMap fun b => Branch.rails [false,b]
def framed : {i : Nat} → Plan i → Plan i
 | _, .leaf s => .leaf (cellsOf s)
 | _, .pair a b => .pair (framed a) (framed b)
 | _, .node b a => .node b (framed a)
theorem frameVal (a : Plan d) :
    Branch.L (val (framed a)) = Spool.body (val a) := by
  induction a with
  | leaf s =>
    change Branch.L (cellsOf s) = Spool.body s
    induction s <;> simp_all [cellsOf,Branch.L,Spool.body]
  | pair a b ha hb =>
    simp only [framed,val,Spool.cat,← ha,← hb,Branch.L,List.flatMap_append]
  | node b a ha =>
    cases b
    · exact ha
    · simp [framed,val,copies,Spool.cat,← ha,Branch.L]
open Branch
def source (a : Plan d) (z : Bits) := Routes60.seed (flag 1) (flag 0)
  (Grove.compile (framed a) ++ (ls d ++ L (data []))) (Indexed.os d ++ Spool.query z)
theorem ready (a : Plan d) (z : Bits) :
    At (source a z) (flag 1) (flag 0) A (L (data (val a))) (Spool.query z) := by
  have t := run (valid (framed a)).2 (u:=source a z) (p:=flag 1) (q:=flag 0)
    (l:=L (data [])) (r:=Spool.query z) (start _ _ _ _)
  rw [frameVal,Spool.frameCat,List.append_nil] at t
  exact t
theorem head (plan : Plan d) (z : Bits) (r : W) :
    Hit Steps (target (if val plan = z then 1 else 0)) (plug (source plan z) r) := by
  have a := ready plan z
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
theorem output (plan : Plan d) (z : Bits) (r : W) :
    Hit Serial (target 1) (plug (source plan z) r) ↔ val plan = z := by
  have t := head plan z r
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
open Rank in
theorem closed (plan : Plan d) (z : Bits) : Closed (source plan z) := by
  have ll (v : Bits) : Clean (L v) := by
    induction v with
    | nil => exact clNil
    | cons b v ih =>
      change Clean (ask b ++ L v)
      cases b <;> simp [ask,ih]

  have cp {i : Nat} (a : Plan i) : Clean (Grove.compile a) := by
    induction a with
    | leaf v => exact ll v
    | pair a b ha hb => simp [Grove.compile,ha,hb]
    | @node i b a ha =>
      have w : Closed (wire (debt a) (Grove.compile a)) := cleanOp B (by simp [mid,ha])
      have j : Closed (sender i (debt a) (i+width a) (Grove.compile a)) :=
        cleanOp A (by simp [payload,w])
      have g : Closed (op A [a0,g0]) := cleanOp A (by simp)
      have m : Closed Signal.mark := cleanOp A (by simp)
      cases b <;> simp [Grove.compile,job,piece,Batch.push,j,g,m]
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

  have a := m (Grove.compile (framed plan) ++ (ls d ++ L (data []))) (flag 1)
    (by trivial) (by simp [cp,ll])
  have b := m (Indexed.os d ++ Spool.query z) (flag 0) (by trivial) (by simp [Spool.query,rr])
  simp [source,Routes60.seed,plain,t,o,f0,Closed,a,b]
#print axioms closed
#print axioms output
#print axioms lowers
#print axioms execute
def stepWords (f : Bool → Bits) (s : Bits) := s.flatMap fun b => copies b (f b)
def generations (f : Bool → Bits) : Nat → Bits → Bits
 | 0,s => s
 | i+1,s => generations f i (stepWords f s)
theorem distributes (f : Bool → Bits) (i : Nat) (s t : Bits) :
    generations f i (s++t) = generations f i s ++ generations f i t := by
  induction i generalizing s t with
  | zero => rfl
  | succ i ih => simp only [generations,stepWords,List.flatMap_append]; exact ih _ _
def forest {i : Nat} (f : Bool → Plan i) : Bits → Plan i → Plan i
 | [],z => z
 | b::s,z => .pair (f b) (forest f s z)
def grow (f : Bool → Bits) : (i : Nat) → Bits → Plan i
 | 0,s => .leaf s
 | i+1,s => forest (fun b => .node b (grow f i (f b))) s (.node false (grow f i []))
theorem emptyGen (f : Bool → Bits) (i : Nat) : generations f i [] = [] := by
  induction i with
  | zero => rfl
  | succ _ ih => exact ih
theorem growVal (f : Bool → Bits) (i : Nat) (s : Bits) :
    val (grow f i s) = generations f i s := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih =>
    rw [grow,generations]
    induction s with
    | nil => exact (ih [])
    | cons b s hs =>
      rw [forest,val,val,ih,hs]
      unfold stepWords
      rw [List.flatMap_cons,distributes]
      cases b <;> simp [copies,distributes]
theorem multi (f : Bool → Bits) (i : Nat) (s z : Bits) (r : W) :
    Hit Serial (target 1) (plug (source (grow f i s) z) r) ↔ generations f i s = z := by
  rw [output,growVal]
def fixed (v : Bits) (_ : Bool) := Cascade.cmdBits v
def schedule (v : Bits) : Nat → Bits → List Bits
 | 0,_ => []
 | i+1,s => List.replicate s.length v ++ schedule v i (stepWords (fixed v) s)
theorem fifo (v : Bits) (i : Nat) (s : Bits) :
    Cascade.fifo (schedule v i s) s = generations (fixed v) i s := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih =>
    let xs := s.map fun b => (b,v)
    have h : xs.map Prod.fst = s ∧ xs.map Prod.snd = List.replicate s.length v ∧
        Batch.prod xs = stepWords (fixed v) s := by
      unfold xs
      induction s with
      | nil => exact ⟨rfl,rfl,rfl⟩
      | cons b s hs =>
        obtain ⟨p,q,j⟩ := hs
        simp only [List.map_cons,Batch.prod,p,q,j,List.length_cons,List.replicate_succ]
        cases b <;> simp [stepWords,copies,fixed,Cascade.update]
    have t := Batch.queue xs [] (schedule v i (stepWords (fixed v) s))
    rw [h.1,h.2.1,h.2.2,List.append_nil,List.nil_append,ih] at t
    exact t
#print axioms multi
#print axioms fifo
theorem emptyAll (f : Bool → Bits) (i : Nat) (s : Bits) :
    generations f i s = [] ↔ ∀ b ∈ s, generations f i [b] = [] := by
  induction s with
  | nil => simp [emptyGen]
  | cons b s ih =>
    rw [show b::s=[b]++s by rfl,distributes,List.append_eq_nil_iff,ih]
    simp
theorem persists (f : Bool → Bits) (i : Nat) (s : Bits)
    (h : generations f i s = []) : generations f (i+1) s = [] := by
  induction i generalizing s with
  | zero => change s = [] at h; rw [h,emptyGen]
  | succ i ih => exact ih _ h
theorem predecessor (f : Bool → Bits) (i : Nat) (b : Bool)
    (hi : generations f (i+2) [b] = []) (lo : generations f (i+1) [b] ≠ []) :
    ∃ c, generations f (i+1) [c] = [] ∧ generations f i [c] ≠ [] := by
  have t := (emptyAll f (i+1) (stepWords f [b])).mp hi
  apply Classical.byContradiction; intro h
  exact lo ((emptyAll f i (stepWords f [b])).mpr (fun c e => Classical.byContradiction fun g => h ⟨c,t c e,g⟩))
theorem stable (f : Bool → Bits) (s : Bits)
    (h : generations f 3 s = []) : generations f 2 s = [] := by
  apply (emptyAll f 2 s).mpr
  intro b hb
  have t := (emptyAll f 3 s).mp h b hb
  apply Classical.byContradiction; intro e
  obtain ⟨c,hc,lc⟩ := predecessor f 1 b t e
  obtain ⟨j,hj,_⟩ := predecessor f 0 c hc lc
  have a : b ≠ c := fun p => e (p.symm ▸ hc)
  have z : b ≠ j := fun p => e (persists f 1 [b] (p.symm ▸ hj))
  have k : c ≠ j := fun p => lc (p.symm ▸ hj)
  cases b <;> cases c <;> cases j <;> contradiction
theorem extinction (f : Bool → Bits) (s : Bits) :
    (∃ i, generations f i s = []) ↔ generations f 2 s = [] := by
  constructor
  · rintro ⟨i,h⟩
    induction i generalizing s with
    | zero => exact persists f 1 s (persists f 0 s h)
    | succ i ih => exact stable f s (ih (stepWords f s) h)
  · exact fun h => ⟨2,h⟩
#print axioms extinction
end Grove
