import Spool
namespace Cascade
open Head45 Head45.Term Return47 Routes60 Dir Indexed Reflection Multi Branch Spool
set_option maxHeartbeats 6000000
variable {u p q : Term} {l r : Wd}
def raw (v : Bits) := op B (L v)
def program : List Bits → Wd
 | [] => []
 | v::vs => raw v :: a0 :: program vs
def cmdBits (v : Bits) := v.flatMap fun b => if b then [true,false] else [false]
def code (s : Bits) := s.map ctrl
def update (b : Bool) (v s : Bits) := cmdBits v ++ (if b then cmdBits v else []) ++ s
def evolve : List Bits → Bits → Bits
 | [],s => s
 | _::_,[] => []
 | v::vs,b::s => evolve vs (update b v s)
theorem cmdEq (v : Bits) : code (cmdBits v) = L v := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    unfold code cmdBits at *
    cases b <;> simp only [List.flatMap_cons, ↓reduceIte,List.map_append,ih] <;> rfl
theorem clear (v : Bits) (a : At u p q B l (L v ++ r)) : At u p q B l r := by
  induction v with
  | nil => exact a
  | cons b v ih =>
    change At u p q B l ((ask b ++ L v) ++ r) at a
    rw [List.append_assoc] at a
    cases b
    · exact ih (rb a)
    · exact ih (rb (cb (rg a)))
theorem onceB (v : Bits) (a : At u p q B l (raw v::r)) :
    At u p q B (L v ++ l) r := clear v (rightStep (i:=B) (w:=L v) a)
theorem step (b : Bool) (v s : Bits)
    (a : At u p q A (code (b::s) ++ l) (raw v::a0::r)) :
    At u p q A (code (update b v s) ++ l) r := by
  cases b
  · have t := ra (onceB v (lb a))
    simpa [update,code,List.map_append,← cmdEq,List.append_assoc] using t
  · have t := ra (onceB v (clear v (retain (i:=B) (w:=L v) (lg a))))
    simpa [update,code,List.map_append,← cmdEq,List.append_assoc] using t
theorem cascade (vs : List Bits) (s : Bits)
    (a : At u p q A (code s ++ l) (program vs ++ r)) :
    ∃ rest : List Bits, At u p q A (code (evolve vs s) ++ l) (program rest ++ r) ∧
      (rest = [] ∨ evolve vs s = []) := by
  induction vs generalizing s with
  | nil => exact ⟨[],a,.inl rfl⟩
  | cons v vs ih =>
    cases s with
    | nil => exact ⟨v::vs,a,.inr rfl⟩
    | cons b s => exact ih _ (step (l:=l) (r:=program vs ++ r) b v s a)
def seedC (vs : List Bits) (s : Bits) := Routes60.seed (flag 1) (flag 0) (code s) (program vs)
theorem dispatch (vs : List Bits) (s : Bits) :
    ∃ x, Go (seedC vs s) (flag (if evolve vs s = [] then 1 else 0)) x := by
  obtain ⟨rest,t,h⟩ := cascade (l:=[]) (r:=[]) (u:=seedC vs s) (p:=flag 1) (q:=flag 0)
    vs s (by simp only [List.append_nil]; exact start _ _ _ _)
  simp only [List.append_nil] at t
  cases f : evolve vs s with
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
theorem output (vs : List Bits) (s : Bits) (r : W) :
    Hit Serial (target 1) (plug (seedC vs s) r) ↔ evolve vs s = [] := by
  obtain ⟨x,_,g⟩ := dispatch vs s
  obtain ⟨l,v⟩ := g r
  have j := sound v
  rw [treeSp,treeSp] at j
  have t : Hit Steps (target (if evolve vs s = [] then 1 else 0)) (plug (seedC vs s) r) := ⟨x::l,j⟩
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
theorem closed (vs : List Bits) (s : Bits) : Closed (seedC vs s) := by
  have ll (v : Bits) : Clean (L v) := by
    induction v with
    | nil => exact clNil
    | cons b v ih =>
      change Clean (ask b ++ L v)
      cases b <;> simp [ask,ih]
  have cc : Clean (code s) := by
    induction s with
    | nil => exact clNil
    | cons b s ih =>
      change Clean (ctrl b :: code s)
      cases b <;> simp [ctrl,ih]
  have pp : Clean (program vs) := by
    induction vs with
    | nil => exact clNil
    | cons v vs ih =>
      have t : Closed (raw v) := cleanOp B (ll v)
      simp [program,t,ih]
  have m (v : Wd) (x : Term) (hx : Closed x) (h : Clean v) : Closed (cells v x) := by
    induction v with
    | nil => exact hx
    | cons b v ih =>
      rw [clCons] at h
      simp [cells,cell,delta,t,Closed,h.1,ih h.2]
  have a := m _ (flag 1) (by trivial) cc
  have b := m _ (flag 0) (by trivial) pp
  simp [seedC,Routes60.seed,plain,t,o,f0,Closed,a,b]
def fifo : List Bits → Bits → Bits
 | [],s => s
 | _::_,[] => []
 | v::vs,b::s => fifo vs (s ++ update b v [])
theorem separation :
    let vs := [[false],[false],[],[]]
    evolve vs [false,true] = [] ∧ fifo vs [false,true] = [false] := by decide
#print axioms closed
#print axioms output
#print axioms separation
end Cascade
