import Cascade
namespace Relay
open Head45 Head45.Term Return47 Routes60 Dir Indexed Reflection Multi
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
structure Cell where
  x : Wd
  y : Wd
  w : Wd
  n : Nat
  k : Nat
structure Valid (c : Cell) : Prop where
  send : ∀ {u p q l r}, At u p q A (c.w ++ l) r → At u p q A l (c.y ++ r)
  sendR : ∀ {u p q l r}, At u p q B l (c.w ++ r) → At u p q A l (c.y ++ r)
  back : ∀ {u p q l r}, At u p q B l (c.y ++ r) → At u p q B (c.x ++ l) r
  pay : ∀ {u p q l r}, At u p q A (c.x ++ (ls c.n ++ l)) (Indexed.os c.k ++ r) → At u p q A l r
def bit : Bool → Cell
 | false => ⟨[b0],[loan 1],[Indexed.pay 1],0,1⟩
 | true => ⟨[g0],[op B [g0],b0],[op A [a0,op B [g0],b0]],1,1⟩
theorem basic (b : Bool) : Valid (bit b) := by
  cases b
  · constructor
    · intro u p q l r a
      exact ra (lb (ra (rb (left (i:=B) (w:=[b0]) (la (la
        (left (i:=A) (w:=[a0,a0,loan 1]) a)))))))
    · intro u p q l r a
      exact ra (lb (ra (rb (left (i:=B) (w:=[b0]) (la (la
        (rightStep (i:=A) (w:=[a0,a0,loan 1]) a)))))))
    · intro u p q l r a
      exact rb (rightStep (i:=B) (w:=[b0]) a)
    · intro u p q l r a
      exact ra (lb a)
  · constructor
    · intro u p q l r a
      have t := left (i:=B) (w:=[g0]) (la (left (i:=A) (w:=[a0,op B [g0],b0]) a))
      exact ra (lb (ca (lg (ca (rg t)))))
    · intro u p q l r a
      have t := left (i:=B) (w:=[g0]) (la (rightStep (i:=A) (w:=[a0,op B [g0],b0]) a))
      exact ra (lb (ca (lg (ca (rg t)))))
    · intro u p q l r a
      exact rb (cb (rg (rightStep (i:=B) (w:=[g0]) a)))
    · intro u p q l r a
      exact ra (lb (ca (lg a)))
def Cell.mid (c : Cell) := ls (c.n+2) ++ (c.w ++ Indexed.os (c.k+1))
def Cell.buf (c : Cell) := Indexed.os (c.k+2) ++ op B c.mid :: ls (c.n+1)
def Cell.up (c : Cell) : Cell :=
  ⟨c.w ++ Indexed.os (c.k+1),op B c.mid :: ls (c.n+1),[op A c.buf],c.n+1,c.k+1⟩
variable {u p q : Term} {l r : Wd} {c : Cell}
theorem clear (h : Valid c) (a : At u p q A (c.w ++ (Indexed.os (c.k+1) ++ (ls (c.n+1) ++ l)))
    (Indexed.os (c.k+1) ++ r)) : At u p q A l r := by
  have t := zerosL (c.k+1) (h.send a)
  rw [ls,List.replicate_succ,List.cons_append] at t
  exact h.pay (ra (h.back (lb t)))
theorem core (h : Valid c) (a : At u p q B (c.mid ++ l) (c.mid ++ r)) :
    At u p q B (c.up.x ++ l) r := by
  simp only [Cell.mid,List.append_assoc] at a
  have t := drainL (c.n+2) a
  -- The first command of a sender must run from the right here.
  have d := h.sendR t
  rw [ls, List.replicate_succ',List.append_assoc] at d
  have v := h.back (lb d)
  change At u p q B ((c.w ++ Indexed.os (c.k+1)) ++ l) r
  rw [List.append_assoc]
  exact lb (h.pay (ra v))
theorem build (h : Valid c) (a : At u p q A (c.buf ++ l) (c.buf ++ r)) :
    At u p q A l (c.up.y ++ r) := by
  simp only [Cell.buf,List.append_assoc,List.cons_append] at a
  have t := core h (left (i:=B) (w:=c.mid) (zerosL (c.k+2) a))
  have v := ra t
  simp only [Cell.up,List.append_assoc] at v
  exact clear h v
theorem lift (h : Valid c) : Valid c.up := by
  constructor
  · intro u p q l r a
    exact build h (left (i:=A) (w:=c.buf) a)
  · intro u p q l r a
    exact build h (rightStep (i:=A) (w:=c.buf) a)
  · intro u p q l r a
    exact drainL (c.n+1) (core h (rightStep (i:=B) (w:=c.mid) a))
  · intro u p q l r a
    simp only [Cell.up,List.append_assoc] at a
    exact clear h a
def stage (b : Bool) : Nat → Cell
 | 0 => bit b
 | d+1 => (stage b d).up
theorem ok (b : Bool) (d : Nat) : Valid (stage b d) := by
  induction d with
  | zero => exact basic b
  | succ d ih => exact lift ih
def line (d : Nat) (s : Bits) := s.flatMap fun b => (stage b d).x
theorem pass (s : Bits) (d : Nat) {tail : Wd}
    (a : At u p q A (line (d+1) s ++ l) r)
    (f : ∀ {r'}, At u p q A l r' → At u p q B tail r') :
    At u p q B (line d s ++ tail) r := by
  induction s generalizing r with
  | nil => exact f a
  | cons b s ih =>
    simp only [line,List.flatMap_cons,stage,Cell.up,List.append_assoc] at a
    have t := ih (zerosL _ ((ok b d).send a))
    have y := (ok b d).back t
    simp only [line,List.flatMap_cons,List.append_assoc] at y ⊢
    exact y
theorem repeatPass (s : Bits) (d : Nat)
    (a : At u p q A (line d s ++ (ls d ++ l)) (Indexed.os d ++ r)) :
    At u p q A (Cascade.code s ++ l) r := by
  induction d with
  | zero =>
    have e : line 0 s = Cascade.code s := by
      clear a
      induction s with
      | nil => rfl
      | cons b s ih =>
        simp only [line,List.flatMap_cons,Cascade.code,List.map_cons] at ih ⊢
        rw [ih]
        cases b <;> rfl
    rw [e] at a
    exact a
  | succ d ih => exact ih (ra (pass s d a (fun t => lb t)))
def post (v : Bits) := op A (Indexed.os (v.length+1) ++ [Cascade.raw v])
theorem spend (v : Bits) (a : At u p q A (Branch.L v ++ l) (Indexed.os v.length ++ r)) :
    At u p q A l r := by
  induction v with
  | nil => exact a
  | cons b v ih =>
    cases b
    · exact ih (ra (lb a))
    · exact ih (ra (lb (ca (lg a))))
theorem write (v : Bits) (a : At u p q A (post v::l) r) :
    At u p q A l (Cascade.raw v::r) := by
  have t := left (w:=Indexed.os (v.length+1) ++ [Cascade.raw v]) (i:=A) a
  simp only [List.append_assoc] at t
  exact spend v (ra (Cascade.clear v (left (i:=B) (w:=Branch.L v) (zerosL (v.length+1) t))))
theorem rear (b : Bool) (v s : Bits)
    (a : At u p q A (line 1 s ++ post v::Spool.ctrl b::l) (a0::r)) :
    At u p q A (Cascade.code (s ++ Cascade.update b v []) ++ l) r := by
  have turn : ∀ {r'}, At u p q A (post v::Spool.ctrl b::l) r' →
      At u p q B (Cascade.code (Cascade.update b v []) ++ l) r' := by
    intro r' h
    cases b
    · have t := Cascade.onceB v (lb (write v h))
      simpa [Cascade.update,Cascade.code,← Cascade.cmdEq] using t
    · have t := Cascade.onceB v (Cascade.clear v (retain (i:=B) (w:=Branch.L v) (lg (write v h))))
      simpa [Cascade.update,Cascade.code,← Cascade.cmdEq,List.append_assoc] using t
  have t := ra (pass s 0 a turn)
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
theorem descend (s : Bits) (d i : Nat)
    (a : At u p q A (line (i+d) s ++ (ls d ++ l)) (Indexed.os d ++ r)) :
    At u p q A (line i s ++ l) r := by
  induction d with
  | zero => exact a
  | succ d ih => exact ih (ra (pass s (i+d) a (fun t => lb t)))
open Cascade in
def source (d : Nat) (b : Bool) (s v : Bits) (vs : List Bits) :=
  Routes60.seed (flag 1) (flag 0) (line (1+d) s ++ (ls d ++ [post v,Spool.ctrl b]))
    (Indexed.os d ++ a0::program vs)
open Cascade
def result (b : Bool) (s v : Bits) (vs : List Bits) := evolve vs (s ++ update b v [])
theorem dispatchR (d : Nat) (b : Bool) (s v : Bits) (vs : List Bits) :
    ∃ x, Go (source d b s v vs) (flag (if result b s v vs = [] then 1 else 0)) x := by
  have a : At (source d b s v vs) (flag 1) (flag 0) A (code (s ++ update b v []) ++ []) (program vs) :=
    rear b v s (descend s d 1 (start _ _ _ _))
  obtain ⟨rest,t,h⟩ := cascade (l:=[]) (r:=[]) vs (s ++ update b v []) (by rw [List.append_nil (program vs)]; exact a)
  change At _ _ _ _ (code (result b s v vs) ++ []) _ at t
  change rest = [] ∨ result b s v vs = [] at h
  simp only [List.append_nil] at t
  cases f : result b s v vs with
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
theorem output (d : Nat) (b : Bool) (s v : Bits) (vs : List Bits) (r : W) :
    Hit Serial (target 1) (plug (source d b s v vs) r) ↔ result b s v vs = [] := by
  obtain ⟨x,_,g⟩ := dispatchR d b s v vs
  obtain ⟨l,path⟩ := g r
  have j := sound path
  rw [treeSp,treeSp] at j
  have t : Hit Steps (target (if result b s v vs = [] then 1 else 0)) (plug (source d b s v vs) r) := ⟨x::l,j⟩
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
theorem closed (d : Nat) (b : Bool) (s v : Bits) (vs : List Bits) : Closed (source d b s v vs) := by
  have ll (v : Bits) : Clean (Branch.L v) := by
    induction v with
    | nil => exact clNil
    | cons b v ih =>
      change Clean (Branch.ask b ++ Branch.L v)
      cases b <;> simp [Branch.ask,ih]
  have cw (z : Bool) (i : Nat) : Clean (stage z i).w := by
    induction i with
    | zero =>
      have t : Closed (op B [g0]) := cleanOp B (by simp)
      have j : Closed (loan 1) := cleanOp B (clLs _)
      cases z
      · exact (clCons _ _).mpr ⟨cleanOp A (by simp [j]),clNil⟩
      · exact (clCons _ _).mpr ⟨cleanOp A (by simp [t]),clNil⟩
    | succ i ih =>
      have m : Closed (op B (stage z i).mid) := cleanOp B (by simp [Cell.mid,ih])
      exact (clCons _ _).mpr ⟨cleanOp A (by simp [Cell.buf,m]),clNil⟩
  have lineOk (x : Bits) : Clean (line (1+d) x) := by
    rw [Nat.add_comm]
    induction x with
    | nil => exact clNil
    | cons h x ih =>
      change Clean ((stage h (d+1)).x ++ line (d+1) x)
      simp [stage,Cell.up,cw,ih]
  have rawOk : Closed (raw v) := cleanOp B (ll v)
  have postOk : Closed (post v) := cleanOp A (by simp [rawOk])
  have cc : Clean (line (1+d) s ++ (ls d ++ [post v,Spool.ctrl b])) := by
    cases b <;> simp [lineOk,postOk,Spool.ctrl]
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
  have rr := m (Indexed.os d ++ a0::program vs) (flag 0) (by trivial) (by simp [pp])
  simp [source,Routes60.seed,plain,t,o,f0,Closed,a,rr]
theorem repair :
    let z := [false]
    result false [true] z [z,[],[]] = [false] ∧
    fifo [z,z,[],[]] [false,true] = [false] ∧
    evolve [z,z,[],[]] [false,true] = [] := by decide
theorem limit :
    let z := [false]
    result false [false,true] [] [z,z,[],[]] = [] ∧
    fifo [[],z,z,[],[]] [false,false,true] = [false] := by decide
#print axioms lift
#print axioms descend
#print axioms rear
#print axioms closed
#print axioms output
#print axioms repair
#print axioms limit
end Relay
