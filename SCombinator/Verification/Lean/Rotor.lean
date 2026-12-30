import Carry
namespace Rotor
open Head45 Head45.Term Return47 Routes60 Dir Indexed Reflection Multi
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
variable {u x p q : Term} {l r : Wd}
def script : List Nat → Wd
 | [] => []
 | k::ks => b0::give k::script ks
def debt : List Nat → Nat
 | [] => 0
 | k::ks => k+1+debt ks
theorem mirror (ks : List Nat) : Grove.Mirror (debt ks) (script ks) := by
  induction ks with
  | nil => exact fun a => a
  | cons k ks ih =>
    intro u p q l r h
    rw [debt,ls,addLs,List.append_assoc] at h
    exact ih (pair k (lb (giveB k (rb h))))
def line (k : Nat) (ks : List Nat) := give k :: script ks
def controller (k : Nat) (ks : List Nat) :=
  Bank49.perm (op B (Grove.mid (debt (k::ks)) (line k ks)))
theorem restart (k : Nat) (ks : List Nat) (a : At u (controller k ks) q A [] r) :
    At u (controller k ks) q B (line k ks) r := by
  obtain ⟨x,g,b,c⟩ := a
  have f : Go (controller k ks ⬝ t x) (op B (Grove.mid (debt (k::ks)) (line k ks))) (Bank49.relay x) :=
    ⟨3,fun _ => ⟨_,rfl⟩⟩
  have j : Next (Bank49.relay x) x := fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩
  have v : Via (Bank49.relay x) x :=
    ⟨fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨10,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩⟩
  have h := act (i:=B) (w:=Grove.mid (debt (k::ks)) (line k ks))
    ((g.thenGo (b x)).thenGo f) (passL j b) (passR v c)
  have m : Grove.Mirror (debt (k::ks)) (line k ks) := by
    intro u p q l r h
    rw [debt,ls,addLs,List.append_assoc] at h
    exact mirror ks (pair k (lb (giveB k h)))
  simpa using Grove.inside m h
def stage (u p : Term) (k : Nat) (ks : List Nat) (n b : Nat) :=
  ∃ x j, b ≤ j ∧ Pre j u x (d x) ∧ Left p (line k ks) x ∧ Right (flag 1) (os n) x
theorem consume {k n b : Nat} {ks : List Nat} (a : stage u p k ks (n+1) b) :
    ∃ x j, b+3 ≤ j ∧ Pre j u x (t x) ∧ Left p (script ks) x ∧ Right (flag 1) (os (n+k)) x := by
  obtain ⟨x,i,hi,g,f,⟨y,h,c⟩⟩ := a
  obtain ⟨j,hj⟩ := h.rd x
  have m : Pre 3 (cell a0 y ⬝ d x) a0 (view y (d x)) := fun _ => ⟨_,rfl⟩
  have v : Via (view y (d x)) y :=
    ⟨fun _ => ⟨18,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨17,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨16,fun _ => ⟨_,rfl⟩⟩⟩
  have z := act (u:=a0 ⬝ view y (d x)) (i:=A) (w:=[])
    (show Go (a0 ⬝ view y (d x)) a0 (view y (d x)) from ⟨0,fun _ => ⟨_,rfl⟩⟩)
    (passL (Bank49.vd _ _) f) (passR v c)
  obtain ⟨w,⟨l,hl⟩,fl,fr⟩ := giveA k z
  rw [Nat.add_comm n k,Indexed.os,addLs]
  exact ⟨w,i+j+3+l,by omega,Preserve.timed (Preserve.timed (Preserve.timed g hj) m) hl,fl,fr⟩
def schedule (f : Nat → Nat) (i n : Nat) := (List.range' i n).map f
def ring (f : Nat → Nat) (m : Nat) := controller (f 0) (schedule f 1 m)
def ready (u : Term) (f : Nat → Nat) (m i n b : Nat) :=
  stage u (ring f m) (f i) (schedule f (i+1) (m-i)) n b
theorem turn {f : Nat → Nat} {m i n b : Nat} (hi : i ≤ m) (a : ready u f m i (n+1) b) :
    ready u f m ((i+1)%(m+1)) (n+f i) (b+3) := by
  obtain ⟨x,j,hj,g,fl,fr⟩ := consume a
  have h : At (x ⬝ t x) (ring f m) (flag 1) A (script (schedule f (i+1) (m-i))) (os (n+f i)) :=
    ⟨x,⟨0,fun _ => ⟨_,rfl⟩⟩,fl,fr⟩
  by_cases e : i=m
  · subst i
    rw [Nat.mod_self]
    rw [Nat.sub_self] at h
    obtain ⟨y,⟨l,k⟩,z⟩ := restart (f 0) (schedule f 1 m) h
    exact ⟨y,j+l,by omega,Preserve.timed g k,z⟩
  · rw [Nat.mod_eq_of_lt (by omega : i+1<m+1)]
    rw [show m-i=m-(i+1)+1 by omega,schedule,List.range'_succ,List.map_cons,script] at h
    obtain ⟨y,⟨l,k⟩,z⟩ := lb h
    exact ⟨y,j+l,by omega,Preserve.timed g k,z⟩
def load (m : Nat) (a : Nat → Bits) : Nat → Bits → Wd
 | _,[] => []
 | i,b::w => Carry.fork b (give (if (a i).isEmpty then 0 else 1)) a0 :: load m a ((i+1)%(m+1)) w
theorem init (m : Nat) (a : Nat → Bits) (i : Nat) (w : Bits)
    (h : At u p q A (load m a i w) r) :
    At u p q A [] (os (Active.labels (m+1) a i w).length ++ r) := by
  induction w generalizing i r with
  | nil => exact h
  | cons b w ih =>
    let k := if (a i).isEmpty then 0 else 1
    obtain ⟨z,g,fl,fr⟩ := Carry.choose b (give k) a0 h
    cases b
    · exact ih _ (act (i:=A) (w:=[]) g fl fr)
    · have l := ih _ (zerosL k (act (w:=os k) (i:=A) g fl fr))
      cases e : (a i).isEmpty <;>
        simpa [k,e,Active.labels,Active.keep,Indexed.os,List.replicate_succ',List.append_assoc] using l
def phase (m j stride i : Nat) := (j+i*stride)%(m+1)
def rate (m : Nat) (a : Nat → Bits) (j : Nat) (v : Bits) (i : Nat) :=
  (Active.labels (m+1) a (phase m j v.length i) v).length
def seed (m : Nat) (a : Nat → Bits) (i : Nat) (w v : Bits) :=
  Routes60.seed (ring (rate m a (Phase.next (m+1) i w.length) v) m) (flag 1) (load m a i w) []
theorem boot (m : Nat) (a : Nat → Bits) (i : Nat) (w v : Bits) :
    ready (seed m a i w v) (rate m a (Phase.next (m+1) i w.length) v) m 0
      (Active.labels (m+1) a i w).length 0 := by
  let f := rate m a (Phase.next (m+1) i w.length) v
  have t := init m a i w (start (ring f m) (flag 1) _ [])
  rw [List.append_nil] at t
  obtain ⟨x,⟨j,g⟩,h⟩ := restart (f 0) (schedule f 1 m) t
  exact ⟨x,j,Nat.zero_le _,g,h⟩
theorem shift (m j d i : Nat) (hi : i ≤ m) :
    Phase.next (m+1) (phase m j d i) d = phase m j d ((i+1)%(m+1)) := by
  unfold Phase.next phase
  rw [Nat.mod_add_mod]
  by_cases e : i=m
  · subst i
    rw [Nat.mod_self,Nat.zero_mul,Nat.add_zero,Nat.add_assoc,← Nat.succ_mul,Nat.add_mul_mod_self_left,Nat.add_zero]
  · rw [Nat.mod_eq_of_lt (by omega : i+1<m+1),Nat.succ_mul,Nat.add_assoc]
def profile (p : Nat) (a : Nat → Bits) (v w : Bits) := ∀ j, j<p →
  Phase.next p j w.length = Phase.next p j v.length ∧
  (Active.labels p a j w).length = (Active.labels p a j v).length
def ok (p : Nat) (a : Nat → Bits) (v : Bits) (r : List Nat) := ∀ h ∈ r, profile p a v (a h)
def family (p : Nat) (a : Nat → Bits) (v : Bits) := ∀ h, h<p → a h = [] ∨ profile p a v (a h)
theorem valid {a : Nat → Bits} {v : Bits} {p i : Nat} (ha : family p a v) (hi : i<p) (w : Bits) :
    ok p a v (Active.labels p a i w) := by
  induction w generalizing i with
  | nil => simp [ok,Active.labels]
  | cons b w ih =>
    intro h hh
    rw [Active.labels,List.mem_append] at hh
    rcases hh with e|e
    · split at e
      · simp at e
        subst h
        rcases ha i hi with z|z
        · simp [Active.keep,z] at *
        · exact z
      · contradiction
    · exact ih (Nat.mod_lt _ (by omega)) _ e
variable {m j i b : Nat} {a : Nat → Bits} {v : Bits} {xs : List Nat}
def config (m j : Nat) (v : Bits) (i : Nat) (xs : List Nat) : Active.State :=
  (phase m j v.length i,xs)
theorem simulate (ha : family (m+1) a v) (hi : i≤m) (hv : ok (m+1) a v xs)
    (t0 : ready u (rate m a j v) m i xs.length b)
    (n : Nat) (live : ∀ k<n, (Cursor.run (Active.step (m+1) a) k (config m j v i xs)).2 ≠ []) :
    ∃ k, ready u (rate m a j v) m k
      (Cursor.run (Active.step (m+1) a) n (config m j v i xs)).2.length (b+3*n) := by
  induction n generalizing i xs b with
  | zero => exact ⟨i,by simpa [config,Cursor.run] using t0⟩
  | succ n ih =>
    cases xs with
    | nil => exact False.elim (live 0 (by omega) rfl)
    | cons h xs =>
      let y := Active.labels (m+1) a (phase m j v.length i) (a h)
      have bound : phase m j v.length i < m+1 := Nat.mod_lt _ (by omega)
      have hp := hv h (by simp) _ bound
      let k := (i+1)%(m+1)
      have e : Active.step (m+1) a (config m j v i (h::xs)) = config m j v k (xs++y) := by
        simp only [config,Active.step,hp.1,shift m j v.length i hi,k,y]
      have g : ok (m+1) a v (xs++y) := by
        intro z hz
        rcases List.mem_append.mp hz with l|l
        · exact hv z (by simp [l])
        · exact valid ha bound _ z l
      have z := turn hi (n:=xs.length) t0
      have d1 : ready u (rate m a j v) m k (xs++y).length (b+3) := by
        rw [List.length_append]; unfold y; rw [hp.2]; exact z
      rw [Active.tail,e,show b+3*(n+1)=b+3+3*n by omega]
      apply ih (i:=k) (Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))) g d1
      intro c hc
      have z1 := live (c+1) (by omega)
      rwa [Active.tail,e] at z1
theorem escape (y z : Term) (r : W) : ¬ Locked (spine (cell a0 y) (d z::r)) := by
  intro h
  have g : Safe ((S ⬝ (S ⬝ a0)) :: t (S ⬝ y) :: d z :: r) := h.2
  cases g with
  | main b _ _ => exact (notSingle b).2 _ rfl
theorem exact (ha : family (m+1) a v) (hi : i≤m) (hv : ok (m+1) a v xs)
    (t0 : ready u (rate m a j v) m i xs.length 0) (r : W) :
    Hit Serial (target 1) (plug u r) ↔ Active.stops (m+1) a (config m j v i xs) := by
  rw [serialHit (rigid 1)]
  constructor
  · intro hit
    apply Classical.byContradiction; intro hn
    have live : ∀ k, (Cursor.run (Active.step (m+1) a) k (config m j v i xs)).2 ≠ [] :=
      fun k e => hn ⟨k,e⟩
    apply absurd ((reflectHit (rigid 1)).mpr hit)
    apply exclude
    intro n
    obtain ⟨_,x,l,b,g,_,f⟩ := simulate ha hi hv t0 (n+1) (fun k _ => live k)
    generalize ee : (Cursor.run (Active.step (m+1) a) (n+1) (config m j v i xs)).2 = ys at f
    cases ys with
    | nil => exact False.elim (live _ ee)
    | cons y ys =>
      obtain ⟨z,h,_⟩ := f
      obtain ⟨j1,gg⟩ := h.rd x
      obtain ⟨tail,d1⟩ := Preserve.timed g gg r
      rw [sp]
      exact ⟨l+j1,_,by omega,d1,escape z x tail⟩
  · intro h
    obtain ⟨n,e,earlier⟩ := Active.first h
    obtain ⟨_,x,l,_,g,_,f⟩ := simulate ha hi hv t0 n earlier
    rw [e] at f
    obtain ⟨j1,gg⟩ := f.rd x
    obtain ⟨tail,d1⟩ := Preserve.timed g gg r
    have t1 := sound d1
    rw [treeSp,treeSp] at t1
    exact ⟨d x::tail,t1⟩
theorem output (ha : family (m+1) a v) (hi : i<m+1) (w : Bits) (r : W) :
    Hit Serial (target 1) (plug (seed m a i w v) r) ↔ Strict.stops (Strict.source a (m+1)) (i,w) := by
  rw [← Active.exactStop hi]
  have z := Rotor.exact ha (i:=0) (j:=Phase.next (m+1) i w.length) (by omega)
    (valid ha hi w) (boot m a i w v) r
  simpa [config,phase,Phase.next,Active.encode] using z
open Rank in
theorem closed (m : Nat) (a : Nat → Bits) (i : Nat) (w v : Bits) : Closed (seed m a i w v) := by
  have gc (n : Nat) : Closed (give n) := cleanOp A (clOs n)
  have sc (ks : List Nat) : Clean (script ks) := by
    induction ks <;> simp_all [script]
  have cc (k : Nat) (ks : List Nat) : Closed (controller k ks) := by
    have hc : Closed (op B (Grove.mid (debt (k::ks)) (line k ks))) :=
      cleanOp B (by simp [Grove.mid,line,gc,sc])
    simp [controller,Bank49.perm,Closed,delta,f0,hc]
  have lc : Clean (load m a i w) := by
    induction w generalizing i with
    | nil => exact clNil
    | cons b w ih =>
      rw [load,clCons]
      exact ⟨by cases b <;> simp [Carry.fork,install,plain,t,T,f0,n0,Closed,gc],ih _⟩
  have z (x : Term) (h : Closed x) (ls : Wd) (hl : Clean ls) : Closed (cells ls x) := by
    induction ls with
    | nil => exact h
    | cons b l ih =>
      rw [clCons] at hl
      simp [cells,cell,delta,t,Closed,hl.1,ih hl.2]
  let f := rate m a (Phase.next (m+1) i w.length) v
  have y := z _ (cc (f 0) (schedule f 1 m)) _ lc
  have cf : Closed (flag 1) := by trivial
  simp [seed,ring,Routes60.seed,plain,t,o,f0,Closed,cells,cf,y,f]
#print axioms simulate
#print axioms output
#print axioms closed
end Rotor
