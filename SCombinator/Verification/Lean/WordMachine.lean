import BinaryTime
import BeaconOnce

/- Generalization of BeaconRow to arbitrary nested writers. The wrapper proof
   is adapted from Beacon.unwrap. The two contracts speak only of word runs
   and the local writer over a free base, never of a detected result. -/
namespace WordMachine
open Head45 Head45.Term Return47 Routes60 Dir Bank49 Indexed Grove DoubleLog RestoreLog
open Bare (Tree)
open Contract (chain)
open Beacon
open LogProof (noDup)
open Rewind144 (snap)
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000
variable {E : Env} {x y z p q : Term} {l r : Wd} {n i : Nat} {w w' : List Bool}
def token (i : Nat) (wrt : Term) : Option Bool → Term
 | none => wrt
 | some _ => atom (i+1)
def Fits (E : Env) (i : Nat) (wrt : Term) (b : Option Bool) :=
 ∀ bit, b = some bit → E i = (Bare.strip (wrt),bit)
theorem unwrap {wrt : Term} (safe : Ok wrt) (closed : Closed wrt) {a : Term} {b : Option Bool} (fit : Fits E i wrt b)
 (ne : a ≠ S) (good : ∀ bit, b = some bit → ∀ {r w}, Notes r w →
   Notes (Lock.note bit (put E a)::r) (w++w')) (empty : b = none → w'=[]) :
 ∃ n, Pass E n (token i wrt b ⬝ a) (wrt ⬝ a) w' := by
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
   refine ⟨_,init (.app safe o ne) [] (by simp [tail]),good b rfl dep,.step ?_ ?_ (.nil _)⟩
   · refine ⟨?_,?_,?_⟩
     · change Bare.D (chain (put E (atom (i+1))) (put E a::r)) ≠ .yes
       rw [deadWrap]; simp
     · exact noDup (E i).1 (Lock.tag (E i).2) (put E a) r (nn E ne)
     · change ¬On (chain (put E (atom (i+1))) (put E a::r))
       simp only [On,Contract.argsChain,List.append_nil,Beacon.put,wrap,Bare.args,List.drop_succ_cons,List.drop_zero]
       intro k
       exact (List.mem_cons.mp k).elim (Ne.symm ((Beacon.fit we o).2.2.2 false)) dep.2
   · simp only [token,Beacon.put,fit b rfl,ground E _ closed]
     exact LeftmostH.carry (.app (.app (.app .S (Bare.strip (wrt))) (Lock.tag b)) (put E a))
       (.app (.app (Bare.strip (wrt)) (put E a)) (Lock.note b (put E a)))
       (by simp [LeftmostH.ar]) rfl r

structure Row where
  ask : Wd
  pen : Term
  add : Wd
  bit : Option Bool

structure Good (a : Row) : Prop where
  question : clean a.ask
  safe : Ok a.pen
  closed : Closed a.pen
  writes : ∃ b c, ∀ x : Term, BinaryRoute.State (a.pen ⬝ x) x x b c A [] a.add

def line (i : Nat) (a : Row) (q : Term) :=
  Rewind144.frame (install (op B a.ask) (rows (token i a.pen a.bit))) q

inductive Test (a : Row) (r : Wd) : Bool → Prop
 | miss {v : Wd} : BinaryRoute.Reach B a.ask (a.ask++r) A [] v → Test a r false
 | hit : BinaryRoute.Reach B a.ask (a.ask++r) B [] [] → Test a r true

def Stored (p : Term) (r : Wd) (x : Term) :=
   ∃ n, BinaryRoute.Rep BinaryRoute.RightQ n (cap p S) r x

variable {a : Row} {b : Bool}

theorem run {i : Dir} {v : Wd}
    (h : Stored p r x) (q wr : Term)
    (d : BinaryRoute.Reach B a.ask (a.ask++r) i [] v) :
   let u := K wr (snap q x)
   ∃ n c, BinaryRoute.State (op B a.ask ⬝ u) u (cap p S) n c i [] v := by
  intro u
  obtain ⟨n,f⟩ := h
  obtain ⟨k,c,m⟩ := d
  have t : BinaryRoute.Within 0 (op B a.ask ⬝ u) (op B a.ask) u :=
    ⟨0,by decide,fun _ => ⟨_,rfl⟩⟩
  have e := BinaryRoute.act t (l:=[]) (p:=u)
    (BinaryRoute.Pass.id _ _ _) (f.pre (BinaryRoute.query q x wr))
  rw [List.append_nil] at e
  exact ⟨_,_,m.run e⟩

theorem shot (ok : Good a) (fit : Fits E i a.pen a.bit)
    (h : Stored p r x) (d : Test a r b) (q : Term) :
    ∃ z n, 14 ≤ n ∧ Pass E n (line i a q ⬝ t x) ((if b then p else q) ⬝ t z)
      (if b then a.bit.toList else []) ∧
      Stored p (if b then a.add++r else r) z ∧ (b=false → z=x) := by
  let y := snap q x
  let wr := token i a.pen a.bit
  let key := K wr y
  have f : Pre 14 (line i a q ⬝ t x) (op B a.ask) key := fun _ => ⟨_,rfl⟩
  obtain ⟨_,_,write⟩ := ok.writes
  cases d with
  | miss g =>
    obtain ⟨_,_,st⟩ := run (a:=a) h q wr g
    obtain ⟨z,⟨k,_,pre⟩,_⟩ := BinaryRoute.missEnd st
    have e : Go (key ⬝ t z) wr (H y z) := ⟨11,fun _ => ⟨_,rfl⟩⟩
    obtain ⟨m,s₀⟩ := (show Go (op B a.ask ⬝ key) key (t z) from ⟨k,pre⟩).thenGo e
    obtain ⟨j,u₀⟩ := unwrap ok.safe ok.closed (a:=H y z) (w':=[]) fit (by simp [H]) (by
      intro bit _ r w dep
      rw [List.append_nil]
      exact .skip bit (put E y) (put E z) dep) (fun _ => rfl)
    obtain ⟨v,_,z₀⟩ := BinaryRoute.finishMiss (q:=q) (x:=x) (z:=z) (write (H y z))
    exact ⟨x,14+m+j+v,by omega,(((plainPass E f).comp (plainPass E s₀)).comp u₀).comp (plainPass E z₀),h,fun _ => rfl⟩
  | hit g =>
    obtain ⟨_,_,st⟩ := run (a:=a) h q wr g
    obtain ⟨z,k,_,pre⟩ := BinaryRoute.capEnd st
    let arg := BinaryRoute.back q x p z
    have e : Go (key ⬝ rho p S z) wr arg := ⟨13,fun _ => ⟨_,rfl⟩⟩
    obtain ⟨m,s₀⟩ := (show Go (op B a.ask ⬝ key) key (rho p S z) from ⟨k,pre⟩).thenGo e
    obtain ⟨j,u₀⟩ := unwrap ok.safe ok.closed (a:=arg) (w':=a.bit.toList) fit
      (by simp [arg,BinaryRoute.back]) (by
        intro bit eq r w dep
        rw [eq]
        exact .live bit (put E y) (put E p) (put E z) dep) (by intro eq; rw [eq]; rfl)
    obtain ⟨_,old⟩ := h
    obtain ⟨v,⟨k,_,z₀⟩,dep⟩ := BinaryRoute.finishHit (q:=q) (x:=x) (p:=p) (z:=z) (write arg) old
    refine ⟨v,14+m+j+k,by omega,?_,⟨_,dep⟩,by simp⟩
    simpa only [List.append_nil,List.nil_append,ite_true] using (((plainPass E f).comp (plainPass E s₀)).comp u₀).comp (plainPass E z₀)
#print axioms shot
end WordMachine
