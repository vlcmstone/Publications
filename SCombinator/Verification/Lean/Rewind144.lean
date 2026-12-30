import Inject143
namespace Rewind144
open Head45 Head45.Term Return47 Routes60 Dir Bank49 Indexed Grove DoubleLog RestoreLog Stack143
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
variable {x y p q u : Term} {a c : Bits} {v w : List Op}
def frame (h x : Term) := T ⬝ pack h ⬝ t x
def snap (x j : Term) := t x ⬝ t j
theorem enter (h x j : Term) : Pre 8 (frame h x ⬝ t j) h (snap x j) := fun _ => ⟨_,rfl⟩
theorem transit (h x : Term) : Via (frame h x) x :=
 ⟨fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨8,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨7,fun _ => ⟨_,rfl⟩⟩⟩
theorem latest (x j : Term) : Via (snap x j) j :=
 ⟨fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨8,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨7,fun _ => ⟨_,rfl⟩⟩⟩
theorem rollback (x j v : Term) : Pre 6 (snap x j ⬝ t v) x (t j) := fun _ => ⟨_,rfl⟩
def cost (w : List Op) := (w.map Stack143.width).sum
theorem pay (w : List Op) : Inject143.pays (cost w) (prog w) := by
 induction w with
 | nil => exact fun g => g
 | cons o w ih =>
   simp only [cost,List.map_cons,List.sum_cons,Stack143.prog,List.flatMap_cons]
   exact Inject143.payCat (shadow o) ih
def scan (w : List Op) := op B (ls (cost w) ++ (prog w ++ [b0]))
theorem probeRead (h : live p a v x) (g : Run (v++w) a c) :
 ∃ z, Go (scan w ⬝ x) x (if c.isEmpty then rho p S z else t z) := by
 have b : Stored x [] x := ⟨fun _ => ⟨0,fun j => ⟨j,rfl⟩⟩,fun _ _ => ⟨0,fun j => ⟨j,rfl⟩⟩⟩
 have k := execOp (i:=B) (w:=ls (cost w) ++ (prog w ++ [b0])) (show Go (scan w ⬝ x) (scan w) x from
   ⟨0,fun _ => ⟨_,rfl⟩⟩) b h
 simp only [List.append_nil,List.append_assoc,List.singleton_append] at k
 have j := bo (Stack143.fetchAll v (r:=a0 :: pile a) (bl (pay w (drain (cost w) k))))
 have e := execute (r:=[]) g (by simpa [Stack143.prog,List.flatMap_append,List.append_assoc] using j :
    Walk (scan w ⬝ x) x (cap p S) A (prog (v++w) ++ [b0]) (pile a ++ []))
 cases c with
 | nil =>
   obtain ⟨y,d,l1,r1⟩ := al e
   obtain ⟨z,k⟩ := bank p S 0 y
   exact ⟨z,((d.thenGo ((show Via y (cap p S) from r1).rd y)).thenGo k).thenGo (l1.extra _ _)⟩
 | cons b c =>
   rw [pile,List.flatMap_cons,List.append_assoc] at e
   obtain ⟨y,d,l1,_⟩ := Stack143.drop b e
   exact ⟨y,d.thenGo (l1.normal y)⟩
#print axioms probeRead
def arm (w : List Op) (o : Op) := install (scan w) (rows (pen o))
def line (w : List Op) (o : Op) (q : Term) := frame (arm w o) q
def Saved (p : Term) (a : Bits) (v : List Op) (x : Term) := Next x p ∧ live p a v x
theorem testLine (o : Op) (h : Saved p a v x) (g : Run (v++w) a c) :
 ∃ z n, 14 ≤ n ∧ Pre n (line w o q ⬝ t x) (if c.isEmpty then p else q) (t z) ∧
 Saved p a (if c.isEmpty then v++[o] else v) z ∧ (c.isEmpty = false → z = x) := by
 let y := snap q x
 let k := K (pen o) y
 have f : Pre 14 (line w o q ⬝ t x) (scan w) k := fun _ => ⟨_,rfl⟩
 have b : live p a v k := passR ((Preserve.kv _ _).chain (latest q x)) h.2
 obtain ⟨z,r⟩ := probeRead b g
 cases d : c.isEmpty <;> rw [d] at r
 · have e : Go (k ⬝ t z) (pen o) (H y z) := ⟨11,fun _ => ⟨_,rfl⟩⟩
   obtain ⟨j,l⟩ := Wire.safe (mirrorOp o) (payOp o) y (H y z) (Preserve.hv _ _)
   have back : Go (H y z ⬝ t j) q (t x) := (ht y z j).thenGo ⟨6,rollback _ _ _⟩
   obtain ⟨m,s⟩ := ((r.thenGo e).thenGo l).thenGo back
   exact ⟨x,14+m,by omega,Preserve.timed f s,h,fun _ => rfl⟩
 · let arg := s y ⬝ rho p S z
   have e : Go (k ⬝ rho p S z) (pen o) arg := ⟨13,fun _ => ⟨_,rfl⟩⟩
   have va : Via arg y := ⟨fun _ => ⟨8,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨7,fun _ => ⟨_,rfl⟩⟩,
       fun _ => ⟨6,fun _ => ⟨_,rfl⟩⟩⟩
   obtain ⟨j,l,t1,r1⟩ := Stack143.emit o (show Next arg p from fun _ => ⟨16,fun _ => ⟨_,rfl⟩⟩)
       (show live p a v arg from passR (va.chain (latest q x)) h.2)
   obtain ⟨m,s1⟩ := (r.thenGo e).thenGo l
   exact ⟨j,14+m,by omega,Preserve.timed f s1,⟨t1,r1⟩,by simp⟩
#print axioms testLine
abbrev Table := List (List Op × Op)
def compile (d : Op) : Table → Term
 | [] => perm (pen d)
 | (w,o)::r => line w o (compile d r)
inductive Select (d : Op) (b : Bits) : Table → Op → Prop where
 | fallback : Select d b [] d
 | hit {w o r} : Run w b [] → Select d b ((w,o)::r) o
 | miss {w o r i z t} : Run w b (z::t) → Select d b r i → Select d b ((w,o)::r) i
variable {d i : Op} {r : Table} {b : Bits}
theorem dispatch (h : Saved p a v x) (g : Run v a b) (s : Select d b r i) :
 ∃ z n, 3 ≤ n ∧ Pre n (compile d r ⬝ t x) p (t z) ∧ Saved p a (v++[i]) z := by
 induction s with
 | fallback =>
   have k : Next (relay x) p := fun l =>
      (show Go (relay x ⬝ t l) x (t l) from ⟨11,fun _ => ⟨_,rfl⟩⟩).thenGo (h.1 l)
   have u : Via (relay x) x := ⟨fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩,
      fun _ => ⟨10,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩⟩
   obtain ⟨z,⟨j,f⟩,l,e⟩ := Stack143.emit d k (show live p a v _ from passR u h.2)
   exact ⟨z,3+j,by omega,Preserve.timed (show Pre 3 (compile d [] ⬝ t x) (pen d) (relay x)
     from fun _ => ⟨_,rfl⟩) f,l,e⟩
 | @hit w o r e =>
   obtain ⟨z,n,k,f,l,_⟩ := testLine (q:=compile d r) o h (Stack143.cat g e)
   exact ⟨z,n,by omega,f,l⟩
 | @miss w o r i z tail e _ ih =>
   obtain ⟨y,n,k,f,l,v1⟩ := testLine (q:=compile d r) o h (Stack143.cat g e)
   have eq : y = x := v1 rfl
   subst y
   obtain ⟨j,m,_,s1,l1⟩ := ih
   exact ⟨j,n+m,by omega,Preserve.timed (show Pre n (compile d ((w,o)::r) ⬝ t x)
     (compile d r) (t x) from f) s1,l1⟩
def seed0 (d : Op) (r : Table) (v : List Op) :=
 Routes60.seed (compile d r) (cap (compile d r) S) [] (store [] v)
def logOf (v : List Op) (f : Nat → Op) : Nat → List Op
 | 0 => v
 | n+1 => logOf v f n ++ [f n]
theorem simulate (s : Nat → Bits) (f : Nat → Op) (init : Run v [] (s 0))
 (policy : ∀ n, Select d (s n) r (f n)) (update : ∀ n, Run [f n] (s n) (s (n+1))) (j : Nat) :
 ∃ z n, 3*j ≤ n ∧ Pre n (seed0 d r v) (compile d r) (t z) ∧
   Saved (compile d r) [] (logOf v f j) z ∧ Run (logOf v f j) [] (s j) := by
 induction j with
 | zero =>
   obtain ⟨x,g,k,h⟩ := start (compile d r) (cap (compile d r) S) [] (store [] v)
   obtain ⟨n,e⟩ := g.thenGo (k x)
   exact ⟨x,n,by omega,e,⟨k,h⟩,init⟩
 | succ j ih =>
   obtain ⟨x,n,l,g,h,e⟩ := ih
   obtain ⟨y,m,k,u,b⟩ := dispatch h e (policy j)
   exact ⟨y,n+m,by omega,Preserve.timed g u,b,Stack143.cat e (update j)⟩
#print axioms dispatch
#print axioms simulate
open Rank in
theorem closed (d : Op) (r : Table) (v : List Op) : Closed (seed0 d r v) := by
 have ct : Closed token := cleanOp A (by simp [Inject143.body])
 have cw : Closed write1 := cleanOp A (by simp [ct])
 have cg : Closed g0 := cleanOp C (by simp)
 have cp : Closed P := cleanOp A (clOs _)
 have cc (o : Op) : Clean (code o) := by
   match o with
   | Op.put true => simp [Stack143.code,cw]
   | Op.put false => simp [Stack143.code,cp]
   | Op.remove => simp [Stack143.code]
   | Op.inspect => simp [Stack143.code,cg]
 have cf (o : Op) : Closed (wire (width o) (code o)) := cleanOp B (by simp [mid,cc])
 have ci (o : Op) : Closed (pen o) := cleanOp A (by simp [Grove.payload,cf])
 have cs (l : List Op) : Clean (Stack143.prog l) := by
   unfold Stack143.prog; induction l <;> simp [*]
 have ca (l : List Op) (i : Op) : Closed (arm l i) := by
   have ck : Closed (scan l) := cleanOp B (by simp [cs])
   simp [arm,rows,pack,install,Head45.w,Closed,ci,ck,T]
 have cd : Closed (compile d r) := by
   induction r with
   | nil => simp [compile,perm,delta,f0,Closed,ci]
   | cons z r ih =>
     obtain ⟨l,i⟩ := z
     simp [compile,line,frame,Closed,T,pack,t,ca,ih]
 have cb : Closed (cap (compile d r) S) := by simp [cap,Head45.d,s,t,Head45.w,Closed,cd]
 have ls1 (l : List Op) : Clean (l.flatMap doc) := by induction l <;> simp [doc, *]
 have z (l : Wd) (h : Clean l) : Closed (cells l (cap (compile d r) S)) := by
   induction l with
   | nil => exact cb
   | cons g l ih =>
     rw [clCons] at h
     simp [cells,cell,delta,t,Closed,h.1,ih h.2]
 have k := z (store [] v) (by simp [Stack143.store,archive,pile,ls1])
 change Closed (o ⬝ plain (compile d r) (cells (store [] v) (cap (compile d r) S)))
 simp [o,plain,t,Closed,f0,cd,k]
#print axioms closed
def table : Table := [([],Op.put false),([Op.remove],Op.put true)]
def states (n : Nat) : Bits := match n%3 with
 | 0 => []
 | 1 => [false]
 | _ => [true,false]
def instr (n : Nat) : Op := match n%3 with
 | 0 => Op.put false
 | 1 => Op.put true
 | _ => Op.inspect
theorem triple (n : Nat) : Select Op.inspect (states n) table (instr n) ∧
 Run [instr n] (states n) (states (n+1)) := by
 unfold states instr
 rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with z|z|z
 · rw [z,show (n+1)%3=1 by omega]
   exact ⟨.hit (.done _),.push (.done _)⟩
 · rw [z,show (n+1)%3=2 by omega]
   exact ⟨.miss (.done _) (.hit (.pop (.done _))),.push (.done _)⟩
 · rw [z,show (n+1)%3=0 by omega]
   exact ⟨.miss (.done _) (.miss (.pop (.done _)) .fallback),.one (.done _)⟩
theorem native (j : Nat) :
 ∃ z n, 3*j ≤ n ∧ Pre n (seed0 Op.inspect table []) (compile Op.inspect table) (t z) ∧
   Saved (compile Op.inspect table) [] (logOf [] instr j) z ∧ Run (logOf [] instr j) [] (states j) :=
 simulate states instr (.done []) (fun n => (triple n).1) (fun n => (triple n).2) j
theorem beyond (n : Nat) : instr n ≠ instr (n+2) := by
 unfold instr
 rcases (show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega) with z|z|z
 · rw [z,show (n+2)%3=2 by omega]; simp
 · rw [z,show (n+2)%3=0 by omega]; simp
 · rw [z,show (n+2)%3=1 by omega]; simp
#print axioms native
#print axioms beyond
theorem capacity (h : Run w a c) : a.length ≤ c.length + 2*w.length := by
 induction h <;> simp only [List.length_cons,List.length_nil] at * <;> omega
def reach : Table → Nat
 | [] => 0
 | (w,_)::r => max (2*w.length) (reach r)
theorem outside (g : Select d a r i) (h : reach r < a.length) : i = d := by
 induction g with
 | fallback => rfl
 | hit k =>
   have b := capacity k
   simp only [reach,List.length_nil] at h b
   omega
 | miss _ _ ih =>
   apply ih
   simp only [reach] at h
   omega
theorem dichotomy (s : Nat → Bits) (f : Nat → Op)
 (policy : ∀ n, Select d (s n) r (f n)) (update : ∀ n, Run [f n] (s n) (s (n+1))) :
 (∀ n, (s n).length ≤ max (s 0).length (reach r + 1)) ∨
 (∃ n b, d = Op.put b ∧ ∀ j, n ≤ j → f j = d ∧ s (j+1) = b :: s j) := by
 by_cases hp : ∃ b, d = Op.put b
 · obtain ⟨b,hb⟩ := hp
   by_cases hu : ∃ n, reach r < (s n).length
   · obtain ⟨n,hn⟩ := hu
     right
     refine ⟨n,b,hb,?_⟩
     have growing (j : Nat) (k : n ≤ j) : reach r < (s j).length := by
       induction k with
       | refl => exact hn
       | @step j _ ih =>
         have u := update j
         rw [outside (policy j) ih,hb] at u
         rw [onlyPush u,List.length_cons]
         omega
     intro j l
     have e := outside (policy j) (growing j l)
     have u := update j
     rw [e,hb] at u
     exact ⟨e,onlyPush u⟩
   · left
     intro n
     have := mt (fun h => Exists.intro n h) hu
     omega
 · left
   have delta {a c : Bits} {o : Op} (h : Run [o] a c) :
      c.length ≤ a.length + 1 ∧ (a.length < c.length → ∃ b, o = Op.put b) := by
     cases h with
     | push k => cases k; simp <;> omega
     | pop k => cases k; simp <;> omega
     | one k => cases k; simp <;> omega
     | zero k => cases k; simp <;> omega
   intro n
   induction n with
   | zero => omega
   | succ n ih =>
     obtain ⟨a,b⟩ := delta (update n)
     by_cases e : reach r < (s n).length
     · rw [outside (policy n) e] at b
       have := mt b hp
       omega
     · omega
#print axioms dichotomy
def installLines (k : Term) : Table → Term
 | [] => k
 | (l,i)::r => installLines (install k [T,T ⬝ pack (arm l i)]) r
def wrap : Table → Term → Term
 | [],y => y
 | (l,i)::r,y => line l i (wrap r y)
theorem generate (r : Table) (k x : Term) :
 Pre (4*r.length) (installLines k r ⬝ x) k (wrap r x) ∧ Via (wrap r x) x := by
 induction r generalizing k with
 | nil => exact ⟨fun xs => ⟨xs,rfl⟩,ident _⟩
 | cons z r ih =>
   obtain ⟨l,i⟩ := z
   obtain ⟨a,b⟩ := ih (install k [T,T ⬝ pack (arm l i)])
   rw [List.length_cons,Nat.mul_succ]
   exact ⟨Preserve.timed a (show Pre 4 (install k [T,T ⬝ pack (arm l i)] ⬝ wrap r x)
     k (line l i (wrap r x)) from fun _ => ⟨_,rfl⟩),(transit _ _).chain b⟩
theorem deep (l r : Bits) (b : Bool) (i : Op) (h : Saved p a v x)
 (g : Run v a (l ++ b :: (r ++ [false]))) :
 ∃ z n, 14 ≤ n ∧ Pre n (line (probe l.length r.length) i q ⬝ t x) (if b then p else q) (t z) ∧
   Saved p a (if b then v++[i] else v) z ∧ (b = false → z = x) := by
 have k := testLine (q:=q) i h (Stack143.cat g (select l r b))
 cases b <;> exact k
#print axioms generate
#print axioms deep
end Rewind144
