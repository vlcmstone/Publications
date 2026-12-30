import RouteSound
namespace RouteTheorem
open Routes60 Dir Indexed DoubleLog RestoreLog PowerWord
open RouteEdges RouteWriter RouteHeader RouteLayout RouteLive
open RouteCPU (State)
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000

def flags (e : Edge) : Bool :=
  if e.lane == 6 then e.skip == 0 else e.lane < 6 && (e.skip == 1 || e.skip == 2)
theorem good {e : Edge} (m : e ∈ rules) :
    (e.lane=6 ∧ e.skip=0) ∨ (e.lane<6 ∧ (e.skip=1 ∨ e.skip=2)) := by
  have g : rules.all flags = true := by decide
  have f := List.all_eq_true.mp g e m
  unfold flags at f
  split at f
  · left; simp_all
  · right; simpa using f
theorem offset {e : Edge} (m : e ∈ rules) :
    ∃ pre post, rules=pre++e::post ∧ e.index=pre.length := by
  obtain ⟨pre,post,q⟩ := List.mem_iff_append.mp m
  refine ⟨pre,post,q,?_⟩
  have a : ∀ (l p : List Edge) (z : Edge) (s : List Edge), IndexedTail l → l=p++z::s → 50-z.index=s.length+1 := by
    intro l p z s h f
    subst l
    induction p with
    | nil => exact h.1
    | cons i p ih => exact ih h.2
  have u := a _ _ _ _ index q
  have t := count
  rw [q,List.length_append,List.length_cons] at t
  omega

variable {R : Dir → Wd → Wd → Prop} (sys : Rules R)
variable {e : Edge} {s : State} {r : Wd}
include sys in
theorem read (m : e ∈ rules) (a : e.owner=s.pc)
    (g : R A (fee e++probe e) (field s e.lane)) :
    if RouteEdges.test s e then R B [] [] else R A [] [] := by
  unfold RouteEdges.test
  rw [beq_iff_eq.mpr a,ite_eq_left rfl]
  rcases good m with ⟨k,t⟩|⟨k,t⟩
  · simp [fee,RouteHeader.probe,field,k,t] at g
    have d := RouteLive.keep sys (l:=[b0,b0]) (r:=[]) g
    simp only [t]
    exact sys.left (i:=B) (w:=[]) (sys.right (i:=A) (w:=[]) (sys.left (i:=B) (w:=[]) d))
  · have ne : e.lane≠6 := by omega
    rw [field,ite_eq_right ne] at g
    simp [fee,RouteHeader.probe,ne] at g
    rcases t with t|t
    · rw [t] at g ⊢
      have d := RouteStack.guard sys (vec s e.lane) (l:=[]) (r:=[]) (by
        rw [List.append_nil,List.append_nil]; exact g)
      change if !Tape.top (vec s e.lane) then R B [] [] else R A [] []
      generalize vec s e.lane = v at d ⊢
      cases v with
      | nil => exact d
      | cons b z => cases b <;> exact d
    · rw [t] at g ⊢
      have d := RouteStack.empty sys (vec s e.lane) (l:=[]) (r:=[]) (by
        rw [List.append_nil,List.append_nil]; exact g)
      change if (vec s e.lane).isEmpty then R B [] [] else R A [] []
      cases c : (vec s e.lane).isEmpty <;> rw [c] at d <;> exact d

theorem routing : RouteLink.Routing := by
  intro s r h e m
  let row := compiled e
  let R := BinaryRoute.Reach B row.ask (row.ask++r)
  have sys := BinaryRoute.reachRules B row.ask (row.ask++r)
  have init : R B row.ask (row.ask++r) := ⟨0,0,.nil⟩
  obtain ⟨z,b,q,d⟩ := RouteHeader.start sys e init
  obtain ⟨x,y,k,f,t⟩ := invariant sys h
  have lane : e.lane<7 := by rcases good m with u|u <;> omega
  obtain ⟨u,v,j,p,l⟩ := t e.lane lane
  change R B (z++g0::RouteHeader.probe e) r at d
  rw [k,j] at d
  obtain ⟨w,c,a⟩ := beginGap sys (k:=2) f d
  obtain ⟨pre,post,hp,hi⟩ := offset m
  rw [hp] at c
  rw [hi,Nat.add_comm] at q
  have res := RouteHeader.seek sys pre post c p q a
  split at res
  · rename_i eq
    have g := read sys m eq (l _ res)
    cases v : RouteEdges.test s e <;> rw [v] at g
    · exact .miss (v:=[]) g
    · exact .hit g
  · rename_i ne
    obtain ⟨_,u⟩ := res
    rw [show RouteEdges.test s e=false by simp [RouteEdges.test,ne]]
    exact .miss u

open Bare Bare.Tree OutputGuard Free Contract Beacon Interfaces BareEvent PersistentCone
open RouteSerial (serialize)
theorem full {n : Nat} (M : Tape.TM n) (p : Fin n) (x y : RouteSerial.Bits) :
 let u := RouteLines.seed (serialize M p x)
 SizeH.nodes u = 3197733 + 15168*(serialize M p x).length ∧
 (RouteCPU.source M p x y ↔ Answer orbit u y) ∧ (RouteCPU.source M p x y ↔ Answer LeftmostH.iter u y) ∧
 (RouteCPU.source M p x y ↔ ∃ t, Path u t ∧ On t ∧ stream t = y) ∧
 (∀ t z, Path u t → On t → Path t z → On z ∧ stream z = stream t ∧ RouteCPU.source M p x (stream t)) ∧
 (∀ f : Nat → Tree, f 0 = u → (Fair f ∨
    ((∀ i, Path (f i) (f (i+1))) ∧ Cofinal Path u f)) →
    (RouteCPU.source M p x y ↔ ∃ j, ∀ k, j ≤ k → On (f k) ∧ stream (f k) = y)) ∧
 (RouteCPU.source M p x y ↔ ∃ j, ∀ k, j ≤ k → On (rounds u k) ∧ stream (rounds u k) = y) ∧
 (∀ a, Path u a → (flat a ↔ fast a = true) ∧ (flat a → On a)) ∧
 (∀ a b c, Path u a → flat a → H a = some b → Path b c → ¬ flat c) ∧
 (RouteCPU.source M p x y ↔ ∃ i t, orbit u i = some t ∧ LeftmostH.iter u i = some t ∧
   flat t ∧ On t ∧ stream t = y ∧
   (∀ j, j<i → ∀ v, (orbit u j = some v ∨ LeftmostH.iter u j = some v) → ¬ On v) ∧
   (∀ j v, (orbit u j = some v ∨ LeftmostH.iter u j = some v) → flat v → i=j ∧ t=v)) :=
  RouteLink.full routing M p x y

theorem dag {n : Nat} (M : Tape.TM n) (p : Fin n) (x y : RouteSerial.Bits) :
   RouteCPU.source M p x y ↔
      ∃ i u v, SharedDAG.start (RouteLines.seed (serialize M p x)) = some u ∧
        SharedDAG.run u i = some v ∧ SharedDAG.accept v = true ∧ SharedDAG.output v = y :=
  RouteTransfer.machine _ _ _ _ (RouteLink.simulate routing M p x)

theorem post {n : Nat} (P : PostBridge.P n) (p : Fin n) (x y : RouteSerial.Bits) :
   PostBridge.Graph P p x y ↔ Answer orbit
     (RouteLines.seed (serialize (PostBridge.compile P) (PostBridge.base p) x)) y :=
  (PostBridge.bridge P p x y).trans (full _ _ _ _).2.1
#print axioms routing
#print axioms full
#print axioms dag
#print axioms post
end RouteTheorem
