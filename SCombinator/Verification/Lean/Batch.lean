import Relay
namespace Batch
open Head45 Head45.Term Return47 Routes60 Dir Indexed Reflection Multi Relay Cascade
set_option maxHeartbeats 6000000
variable {u p q : Term} {l r : Wd}
def push : Bool → Wd
 | false => [Signal.mark]
 | true => [op A [a0,g0],b0]
theorem pushCtrl (b : Bool) (a : At u p q A (push b ++ l) r) :
    At u p q A l (Spool.ctrl b :: r) := by
  cases b
  · exact Signal.markA a
  · exact ra (lb (ca (lg (la (left (i:=A) (w:=[a0,g0]) a)))))
abbrev Jobs := List Spool.Job
def jobs : Jobs → Wd
 | [] => []
 | (b,v)::xs => post v::(push b ++ jobs xs)
def prod : Jobs → Bits
 | [] => []
 | (b,v)::xs => update b v [] ++ prod xs
theorem queue (xs : Jobs) (s : Bits) (vs : List Bits) :
    fifo (xs.map Prod.snd ++ vs) (xs.map Prod.fst ++ s) = fifo vs (s ++ prod xs) := by
  induction xs generalizing s with
  | nil => simp [prod]
  | cons x xs ih =>
    obtain ⟨b,v⟩ := x
    simp only [List.map_cons,List.cons_append,fifo,List.append_assoc,prod]
    rw [ih,List.append_assoc]
theorem fill (xs : Jobs)
    (a : At u p q A (jobs xs ++ b0::l) r) :
    At u p q B (Cascade.code (prod xs) ++ l) r := by
  induction xs generalizing r with
  | nil => exact lb a
  | cons x xs ih =>
    obtain ⟨b,v⟩ := x
    simp only [jobs,List.cons_append,List.append_assoc] at a
    have t := ih (pushCtrl b (write v a))
    cases b
    · have h := onceB v (rb t)
      simpa [prod,update,Cascade.code,← cmdEq,List.append_assoc] using h
    · have h := onceB v (Cascade.clear v (retain (i:=B) (w:=Branch.L v) (rg t)))
      simpa [prod,update,Cascade.code,← cmdEq,List.append_assoc] using h
theorem generation (xs : Jobs) (s : Bits)
    (a : At u p q A (line 1 s ++ (jobs xs ++ b0::l)) (a0::r)) :
    At u p q A (Cascade.code (s ++ prod xs) ++ l) r := by
  have t := ra (pass s 0 a (fun h => fill xs h))
  have e : line 0 s = Cascade.code s := by
    clear t a
    induction s with
    | nil => rfl
    | cons b s ih =>
      simp only [line,List.flatMap_cons,Cascade.code,List.map_cons] at ih ⊢
      rw [ih]
      cases b <;> rfl
  rw [e] at t
  simpa [Cascade.code,List.append_assoc] using t
def seedB (xs : Jobs) (vs : List Bits) := Routes60.seed (flag 1) (flag 0)
  (jobs xs ++ [b0]) (a0::Cascade.program vs)

theorem call (xs : Jobs) (vs : List Bits) :
    ∃ x, Go (seedB xs vs) (flag (if evolve vs (prod xs) = [] then 1 else 0)) x := by
  have a : At (seedB xs vs) (flag 1) (flag 0) A (Cascade.code (prod xs) ++ []) (Cascade.program vs) :=
    ra (fill xs (l:=[]) (start _ _ _ _))
  obtain ⟨rest,t,h⟩ := cascade (l:=[]) (r:=[]) vs (prod xs) (by rw [List.append_nil (Cascade.program vs)]; exact a)
  simp only [List.append_nil] at t
  cases f : evolve vs (prod xs) with
  | nil =>
    rw [f] at t
    obtain ⟨x,g,b,_⟩ := t
    exact ⟨_,g.thenGo ((show Next x (flag 1) from b) x)⟩
  | cons b s =>
    rw [f] at t h
    have e := h.resolve_right (by simp)
    subst rest
    cases b
    · obtain ⟨x,g,_,b⟩ := lb t
      exact ⟨_,g.thenGo ((show Via x (flag 0) from b).rd x)⟩
    · obtain ⟨x,g,_,b⟩ := lg t
      exact ⟨_,g.thenGo ((show Via x (flag 0) from b).re x)⟩
theorem output (xs : Jobs) (vs : List Bits) (r : W) :
    Hit Serial (target 1) (plug (seedB xs vs) r) ↔ evolve vs (prod xs) = [] := by
  obtain ⟨x,_,g⟩ := call xs vs
  obtain ⟨l,path⟩ := g r
  have j := sound path
  rw [treeSp,treeSp] at j
  have t : Hit Steps (target (if evolve vs (prod xs) = [] then 1 else 0)) (plug (seedB xs vs) r) := ⟨x::l,j⟩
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
theorem closed (xs : Jobs) (vs : List Bits) : Closed (seedB xs vs) := by
  have ll (v : Bits) : Clean (Branch.L v) := by
    induction v with
    | nil => exact clNil
    | cons b v ih =>
      change Clean (Branch.ask b ++ Branch.L v)
      cases b <;> simp [Branch.ask,ih]

  have cc : Clean (jobs xs ++ [b0]) := by
    induction xs with
    | nil => simp [jobs]
    | cons x xs ih =>
      obtain ⟨b,v⟩ := x
      have rv : Closed (raw v) := cleanOp B (ll v)
      have pv : Closed (post v) := cleanOp A (by simp [rv])
      have g : Closed (op A [a0,g0]) := cleanOp A (by simp)
      have m : Closed Signal.mark := cleanOp A (by simp)
      rw [jobs,List.cons_append,List.append_assoc]
      cases b <;> simp [push,pv,g,m,ih]
  have pp : Clean (program vs) := by
    induction vs with
    | nil => exact clNil
    | cons v vs ih =>
      have t : Closed (raw v) := cleanOp B (ll v)
      simp [Cascade.program,t,ih]
  have m (v : Wd) (x : Term) (hx : Closed x) (h : Clean v) : Closed (cells v x) := by
    induction v with
    | nil => exact hx
    | cons b v ih =>
      rw [clCons] at h
      simp [cells,cell,delta,t,Closed,h.1,ih h.2]
  have a := m _ (flag 1) (by trivial) cc
  have rr := m (a0::program vs) (flag 0) (by trivial) (by simp [pp])
  simp [seedB,Routes60.seed,plain,t,o,f0,Closed,a,rr]

theorem repair :
    let z := [false]
    let xs : Jobs := [(false,[]),(false,z),(true,z)]
    evolve [[],[]] (prod xs) = [false] ∧
    fifo [[],z,z,[],[]] [false,false,true] = [false] := by decide
theorem limit :
    let z := [false]
    let xs : Jobs := [(false,[false,true])]
    evolve [z,z,[],[],[]] (prod xs) ≠ fifo [z,z,[],[],[]] (prod xs) := by decide
#print axioms repair
#print axioms limit
#print axioms queue
#print axioms generation
#print axioms closed
#print axioms output
end Batch
