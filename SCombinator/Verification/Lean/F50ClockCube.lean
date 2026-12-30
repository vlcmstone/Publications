import F50ClockArm
import F50Eight

/- Start all the final probes on one common reduct. Every local clock
   is measured on its own occurrence, not on the interleaved stream. -/
namespace Fixed50.LastClock
open Bare Bare.Tree Relay Physical
open Relay.Engine (K Y slots)
open Relay.Taps.Model (short)
open Contract (chain)
open Growth (leaves)
open OutputGuard (J)
set_option maxHeartbeats 2600000
set_option maxRecDepth 12288

open Free
open Relay.Fibre (Live)
open Cube (Layout Mask Incl Cost gap)
open Subtree (Node Complete project appendCut)

variable {n : Nat} {p : Fin n} {M : ROM.Machine n}
  {x y : Tree} {d e : List (Nat × Word)} {f g : Mask → Tree}

def SetUp (d : List (Nat × Word)) (x : Tree) (f : Mask → Tree) :=
  ∀ i w, (i,w) ∈ d → ∃ (s : Word) (z : Tree) (r : List Tree) (t u : Tree),
    project s x=chain (term z) r ∧ Probe z r u w ∧
    Beacon.Trace 65 (chain (term z) r) t ∧ ¬Beacon.On t ∧ LeftmostH.L t=some u ∧
    ∀ a, project s (f a)=if a i then u else t

theorem SetUp.seen (h : SetUp d x f) : Subtree.Seen d f := by
  intro i w m
  obtain ⟨s,z,r,t,u,_,b,c,v,l,g⟩ := h i w m
  exact ⟨s,t,u,g,persistent ⟨z,r,b,c,v,l⟩⟩

theorem SetUp.extend (h : SetUp d x f) (l : List Tree) :
    SetUp d (chain x l) (fun b => chain (f b) l) := by
  intro i w m
  obtain ⟨s,z,r,t,u,a,b,c,v,e,g⟩ := h i w m
  exact ⟨List.replicate l.length false ++ s,z,r,t,u,(appendCut _ _ _).trans a,b,c,v,e,
    fun j => (appendCut _ _ _).trans (g j)⟩

theorem SetUp.join (h : SetUp d x f) (k : SetUp e y g) :
    SetUp (d++e) (app x y) (fun b => app (f b) (g b)) := by
  intro i w m
  rcases List.mem_append.mp m with j|j
  · obtain ⟨s,z,r,t,u,a⟩ := h i w j
    exact ⟨false::s,z,r,t,u,a⟩
  · obtain ⟨s,z,r,t,u,a⟩ := k i w j
    exact ⟨true::s,z,r,t,u,a⟩

theorem running {r : List Tree} : Live (chain J (Beacon.flag::r)) := by
  intro k
  induction k with
  | zero => exact ⟨_,rfl⟩
  | succ k ih =>
    obtain ⟨z,h⟩ := ih
    have b : Beacon.On z := Beacon.remain (Free.path h)
    obtain ⟨v,f,_⟩ := LeftmostH.active z (Beacon.high b)
    exact ⟨v,by rw [orbit,h];exact f⟩

def Staged (x : Tree) (d : List (Nat × Word)) :=
  ∃ (y : Tree) (f : Mask → Tree), Path x y ∧ Live y ∧ Layout (d.map Prod.fst) y f ∧ SetUp d y f

theorem stage {l} (plan : Complete M l d) (h : From p M l x) : Staged x d := by
  induction plan generalizing x with
  | endAt j c w =>
    change Clocked x w at h
    obtain ⟨k,z,r,u,a,b⟩ := h
    have keep := b
    obtain ⟨l,_,rfl,_,_,_,_,tr⟩ := keep
    obtain ⟨t,c,off,step⟩ := cutLast (k:=65) tr
    have live := (running (r:=l)).up (Divide.path tr)
    refine ⟨_,_,Divide.path a,live,Gate.firstTerminal j (Divide.path c) off
      (LeftmostH.sound step),?_⟩
    intro i v m
    cases List.mem_singleton.mp m
    exact ⟨[],z,r,t,_,rfl,b,c,off,step,fun _ => rfl⟩
  | @fork d e c _ _ ih jh =>
    change ∃ t, Path x t ∧ Node p M c t at h
    obtain ⟨t,k,z⟩ := h
    obtain ⟨br,r,u,b⟩ := divide z
    obtain ⟨a,F,q,v,m,hf⟩ := ih (b false)
    obtain ⟨a',G,q',_,m',hg⟩ := jh (b true)
    have path := (k.trans u).trans (Free.under (q.pair q') (Free.same r))
    refine ⟨_,_,path,(v.ap a').extra r,?_,(hf.join hg).extend r⟩
    rw [List.map_append]
    exact Gate.tail (Layout.join v m m') (v.ap a') r

theorem realize (p : Fin n) (M : ROM.Machine n) (z : Word)
    (plan : Complete M (Contract.input p z,none) d) : Staged (atInput p M z) d := by
  obtain ⟨t,h,v⟩ := Subtree.launch p M z
  have g : From p M (Contract.input p z,none) t := ⟨t,.nil _,v⟩
  obtain ⟨a,f,k,l,u,b⟩ := stage plan g
  let r := Subtree.extra (channel (file p M) z)
  exact ⟨_,_,h.trans (Free.under k (Free.same r)),l.extra r,Gate.tail u l r,b.extend r⟩

theorem eight :
    ∃ (a : Tree) (f : Mask → Tree) (vs : List Tree),
      Path Eight.x a ∧ Layout Eight.ids a f ∧ SetUp Eight.frontier a f ∧
      Subtree.Seen Eight.frontier f ∧ vs.length=256 ∧ vs.Nodup ∧
      (∀ t, t ∈ vs ↔ ∃ b, f b=t) ∧ (∀ t ∈ vs, Path Eight.x t) ∧
      ∀ b c, (Path (f b) (f c) ↔ Incl Eight.ids b c) ∧
        (Incl Eight.ids b c → Cost (gap Eight.ids b c) (f b) (f c) ∧
          ∀ k, Cost k (f b) (f c) → gap Eight.ids b c ≤ k) := by
  obtain ⟨a,f,h,_,l,s⟩ := realize 0 Eight.table [] Eight.plan
  have d : Eight.ids.Nodup := by decide
  obtain ⟨vs,n,m,r,p⟩ := Cube.vertices l d
  exact ⟨a,f,vs,h,l,s,s.seen,n,m,r,fun t e => h.trans (p t e),
    fun _ _ => ⟨l.order,Cube.cube_distance l⟩⟩

#print axioms Fixed50.LastClock.SetUp.seen
#print axioms Fixed50.LastClock.SetUp.extend
#print axioms Fixed50.LastClock.SetUp.join
#print axioms Fixed50.LastClock.running
#print axioms Fixed50.LastClock.stage
#print axioms Fixed50.LastClock.realize
#print axioms Fixed50.LastClock.eight
end Fixed50.LastClock
