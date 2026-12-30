import BeaconTrace
namespace Beacon
open Head45 Head45.Term Return47 Routes60 Dir Bank49 Indexed Grove DoubleLog RestoreLog
open Bare (Tree)
open Contract (chain)
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000


open LogProof (Dup noDup)
variable {E : Env} {x y z p q : Term} {l : Wd} {n i d : Nat} {s t₁ u : Tree} {w w' : List Bool}

open Stride
variable {vs ws : List (Update d)} {c : Store d}
theorem inkGround (ws : List (Update d)) : Closed (ink ws) := by
 apply Rank.cleanOp
 rw [Rank.clCat]
 refine ⟨Rank.clOs _,?_⟩
 generalize docs ws = l
 induction l with
 | nil => exact Rank.clNil
 | cons a l ih =>
   have b : Closed (give a.val) := Rank.cleanOp A (Rank.clOs _)
   have e : Closed (Pn (M d) a) := Rank.cleanOp B (by simp [mid,X,U,b])
   rw [stream,List.flatMap_cons,Rank.clCat]
   exact ⟨by simp [tile,e],ih⟩
theorem streamOK' (m : Nat) (v : List Digit) : clean (stream m v) := by
 induction v with
 | nil => exact Beacon.nil
 | cons n v ih =>
   have a : Ok (give n.val) := opOK A (O _)
   have b : Ok (Pn m n) := opOK B (by simp [mid,X,U,a])
   rw [stream,List.flatMap_cons]
   exact cat.mpr ⟨by simp [tile,b],ih⟩
theorem inkOK (ws : List (Update d)) : Ok (ink ws) :=
 opOK A (cat.mpr ⟨O _,streamOK' _ _⟩)
def token (i : Nat) (ws : List (Update d)) : Option Bool → Term
 | none => ink ws
 | some _ => atom (i+1)
def Fits (E : Env) (i : Nat) (ws : List (Update d)) (b : Option Bool) :=
 ∀ bit, b = some bit → E i = (Bare.strip (ink ws),bit)
theorem unwrap {a : Term} {b : Option Bool} (fit : Fits E i ws b)
 (ne : a ≠ S) (good : ∀ bit, b = some bit → ∀ {r w}, Notes r w →
   Notes (Lock.note bit (put E a)::r) (w++w')) (empty : b = none → w'=[]) :
 ∃ n, Pass E n (token i ws b ⬝ a) (ink ws ⬝ a) w' := by
 cases b with
 | none =>
   rw [empty rfl]
   refine ⟨0,?_⟩
   intro we v r w dep
   exact ⟨r,v,by simpa using dep,.nil _⟩
 | some b =>
   refine ⟨1,?_⟩
   intro we v r w dep
   have o : Ok a := v.2.1 a (by simp [token,spine])
   refine ⟨_,init (.app (inkOK _) o ne) [] (by simp [tail]),good b rfl dep,.step ?_ ?_ (.nil _)⟩
   · refine ⟨?_,?_,?_⟩
     · change Bare.D (chain (put E (atom (i+1))) (put E a::r)) ≠ .yes
       rw [deadWrap]; simp
     · exact noDup (E i).1 (Lock.tag (E i).2) (put E a) r (nn E ne)
     · change ¬On (chain (put E (atom (i+1))) (put E a::r))
       simp only [On,Contract.argsChain,List.append_nil,put,wrap,Bare.args,List.drop_succ_cons,List.drop_zero]
       intro k
       exact (List.mem_cons.mp k).elim (Ne.symm ((Beacon.fit we o).2.2.2 false)) dep.2
   · simp only [token,put,fit b rfl,ground E _ (inkGround ws)]
     exact LeftmostH.carry (.app (.app (.app .S (Bare.strip (ink ws))) (Lock.tag b)) (put E a))
       (.app (.app (Bare.strip (ink ws)) (put E a)) (Lock.note b (put E a)))
       (by simp [LeftmostH.ar]) rfl r
def codedLine (i : Nat) (b : Option Bool) (k : Fin d) (ws : List (Update d)) (q : Term) :=
 Rewind144.frame (install (query k) (rows (token i ws b))) q

open Rewind144 in
theorem rowPass (k : Fin d) (ws : List (Update d)) (b : Option Bool)
 (fit : Fits E i ws b) (h : Saved p vs x) (g : Models c vs) :
 ∃ z n, 14 ≤ n ∧ Pass E n (codedLine i b k ws q ⬝ t x) ((if c k=0 then p else q) ⬝ t z)
   (if c k=0 then b.toList else []) ∧
 Saved p (if c k=0 then ws++vs else vs) z ∧ (c k ≠ 0 → z = x) := by
 let y := snap q x
 let key := K (token i ws b) y
 have f : Pre 14 (codedLine i b k ws q ⬝ t x) (query k) key := fun _ => ⟨_,rfl⟩
 have liveKey : Stride.live p vs key := passR ((Preserve.kv _ _).chain (latest q x)) h.2
 obtain ⟨z,r⟩ := Stride.read k g liveKey
 by_cases hn : c k ≠ 0
 · simp only [ite_eq_right hn] at r ⊢
   have e : Go (key ⬝ t z) (token i ws b) (H y z) := ⟨11,fun _ => ⟨_,rfl⟩⟩
   obtain ⟨m,s₀⟩ := r.thenGo e
   obtain ⟨a,u₀⟩ := unwrap (a:=H y z) (w':=[]) fit (by simp [H]) (by
     intro bit _ r w dep
     rw [List.append_nil]
     exact .skip bit (put E y) (put E z) dep) (fun _ => rfl)
   obtain ⟨j,l⟩ := Stride.safe (M d) (docs ws) y (H y z) (Preserve.hv _ _)
   have back : Go (H y z ⬝ t j) q (t x) := (ht y z j).thenGo ⟨6,rollback _ _ _⟩
   obtain ⟨v,z₀⟩ := l.thenGo back
   exact ⟨x,14+m+a+v,by omega,(((plainPass E f).comp (plainPass E s₀)).comp u₀).comp (plainPass E z₀),h,fun _ => rfl⟩
 · have hc := Classical.byContradiction hn
   simp only [ite_eq_left hc] at r ⊢
   let arg := s y ⬝ rho p S z
   have e : Go (key ⬝ rho p S z) (token i ws b) arg := ⟨13,fun _ => ⟨_,rfl⟩⟩
   obtain ⟨m,s₀⟩ := r.thenGo e
   obtain ⟨a,u₀⟩ := unwrap (a:=arg) (w':=b.toList) fit (by simp [arg]) (by
     intro bit eq r w dep
     rw [eq]
     exact .live bit (put E y) (put E p) (put E z) dep) (by intro eq; rw [eq]; rfl)
   have va : Via arg y := ⟨fun _ => ⟨8,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨7,fun _ => ⟨_,rfl⟩⟩,
       fun _ => ⟨6,fun _ => ⟨_,rfl⟩⟩⟩
   obtain ⟨j,l,t1,r1⟩ := Stride.emit ws (show Next arg p from fun _ => ⟨16,fun _ => ⟨_,rfl⟩⟩)
       (show Stride.live p vs arg from passR (va.chain (latest q x)) h.2)
   obtain ⟨v,z₀⟩ := l
   refine ⟨j,14+m+a+v,by omega,?_,⟨t1,r1⟩,by simp [hc]⟩
   simpa only [List.append_nil,List.nil_append] using (((plainPass E f).comp (plainPass E s₀)).comp u₀).comp (plainPass E z₀)
end Beacon
