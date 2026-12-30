import Branch
namespace Resume
open Head45 Head45.Term Return47 Routes60 Dir Indexed Reflection Multi Branch
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
variable {u p q : Term} {l r : Wd} {k : Nat}
def leftTape (i : Nat) (w : Bits) := ls (2*i) ++ L (rails w)
def tape (k : Nat) (z : Bits) (r : Wd) := Branch.R k (rails z) ++ a0::r
def dist : Bits → Bits → Nat
 | b::w,c::z => if b=c then dist w z else dist w z+1
 | _,_ => 0
theorem size (w : Bits) : (rails w).length = 2*w.length := by
  induction w <;> simp [rails, *] <;> omega
theorem bypass (v : Bits) (a : At u p q A (ls v.length ++ l) (Branch.R k v ++ r)) :
    At u p q A l r := by
  induction v with
  | nil => exact a
  | cons b v ih =>
    simp only [Branch.R,List.flatMap_cons,List.append_assoc] at a
    exact ih (Branch.take (k:=k) b (l:=ls v.length ++ l) a)
theorem spill (v : Bits) (i n : Nat) (eq : n=v.length+1+2*i)
    (a : At u p q A (ls n ++ l) (Branch.R k v ++ a0::r)) :
    At u p q A (ls (2*i) ++ l) r := by
  rw [show n=v.length+(2*i+1) by omega,ls,addLs,List.append_assoc] at a
  exact ra (lb (bypass (k:=k) v (l:=ls (2*i+1) ++ l) a))
theorem app (n : Nat) (w : Wd) : ls (n+1) ++ w = ls n ++ b0::w := by
  rw [ls,List.replicate_succ',List.append_assoc]; rfl
theorem resume (i : Nat) (b : Bool) (w z : Bits) (eq : k=2*(i+1+z.length))
    (a : At u p q A (L (rails (b::w))) (tape k ((!b)::z) r)) :
    At u p q A (leftTape (i+1) w) r := by
  simp only [tape,rails,Branch.R,List.flatMap_cons,List.append_assoc] at a
  cases b with
  | true =>
    apply spill (k:=k) (true::rails z) (i+1) (k+2)
    · rw [List.length_cons,size]; omega
    · rw [app,app]
      exact double (k:=k) a
  | false =>
    apply spill (k:=k) (rails z) (i+1) (k+1)
    · rw [size]; omega
    · rw [app]
      exact double (k:=k) (ra (lb a))
theorem advance (b : Bool) (w z : Bits)
    (a : At u p q A (L (rails (b::w))) (tape k (b::z) r)) :
    At u p q A (L (rails w)) (tape k z r) := by
  simp only [tape,rails,Branch.R,List.flatMap_cons,List.append_assoc] at a
  exact same (k:=k) (!b) (l:=L (rails w)) (r:=tape k z r)
    (same (k:=k) b (l:=ask (!b) ++ L (rails w)) (r:=slot k (!b) ++ tape k z r) a)
theorem restart (v w z : Bits)
    (a : At u p q A (leftTape v.length w) (tape k (v++z) r)) :
    At u p q A (L (rails w)) (tape k z r) := by
  have h : rails (v++z) = rails v ++ rails z := by
    clear a; induction v <;> simp [rails, *]
  unfold leftTape tape at a
  rw [← size,h,Branch.R,List.flatMap_append,List.append_assoc] at a
  exact bypass (k:=k) (rails v) a
def scan (i : Nat) : Bits → Bits → Option (Nat × Bits)
 | b::w,c::z => if b=c then scan (i+1) w z else some (i+1,w)
 | _,_ => none
def out (u : Term) (j : Nat) := ∃ x, Go u (flag j) x
theorem one (i : Nat) (w z : Bits) (h : w.length=z.length) (e : k=2*(i+z.length))
    (a : At u (flag 1) q A (L (rails w)) (tape k z r)) :
    match scan i w z with
    | none => out u 1
    | some (j,v) => At u (flag 1) q A (leftTape j v) r ∧ i<j ∧ i+w.length=j+v.length := by
  induction w generalizing i z with
  | nil =>
    obtain ⟨x,g,b,_⟩ := a
    exact ⟨_,g.thenGo ((show Next x (flag 1) from b) x)⟩
  | cons b w ih =>
    cases z with
    | nil => simp at h
    | cons c z =>
      simp only [List.length_cons] at h e
      by_cases d : b=c
      · subst c
        simp only [scan]
        have t := ih (i+1) z (by omega) (by omega) (advance b w z a)
        cases f : scan (i+1) w z with
        | none => rw [f] at t; exact t
        | some x =>
          obtain ⟨j,v⟩ := x
          rw [f] at t
          obtain ⟨s,hj,hv⟩ := t
          exact ⟨s,by omega,by simp only [List.length_cons]; omega⟩
      · simp only [scan,d]
        have t : c = !b := by cases b <;> cases c <;> simp_all
        subst c
        exact ⟨resume i b w z (by omega) a,by omega,by simp only [List.length_cons]; omega⟩
def rows (k : Nat) : List Bits → Wd
 | [] => []
 | z::zs => tape k z (rows k zs)
def run (i : Nat) (w : Bits) : List Bits → Nat
 | [] => 0
 | z::zs => match scan i w (z.drop i) with
   | none => 1
   | some (j,v) => run j v zs
theorem rounds (zs : List Bits) (i : Nat) (w : Bits)
    (len : ∀ z ∈ zs, List.length z = i+w.length)
    (e : k=2*(i+w.length)) (pos : 0<i ∨ zs ≠ [])
    (a : At u (flag 1) (flag 0) A (leftTape i w) (rows k zs)) :
    out u (run i w zs) := by
  induction zs generalizing i w with
  | nil =>
    cases i with
    | zero => simp at pos
    | succ i =>
      unfold leftTape at a
      rw [Nat.mul_succ] at a
      obtain ⟨x,g,_,b⟩ := lb a
      exact ⟨_,g.thenGo ((show Via x (flag 0) from b).rd x)⟩
  | cons z zs ih =>
    have l := len z (by simp)
    have ht : (z.take i).length = i := by rw [List.length_take]; omega
    have hd : (z.drop i).length = w.length := by rw [List.length_drop]; omega
    have t := one (k:=k) (r:=rows k zs) i w (z.drop i) hd.symm (by omega)
      (restart (z.take i) w (z.drop i) (by rw [ht,List.take_append_drop]; exact a))
    rw [run]
    cases f : scan i w (z.drop i) with
    | none => rw [f] at t; exact t
    | some x =>
      obtain ⟨j,v⟩ := x
      rw [f] at t
      obtain ⟨s,hj,hv⟩ := t
      exact ih j v (fun y hy => (len y (by simp [hy])).trans hv) (by omega) (.inl (by omega)) s
theorem spec (i : Nat) (w z : Bits) :
    match scan i w z with
    | none => dist w z = 0
    | some (j,v) => i<j ∧ v.length < w.length ∧ dist w z = dist v (z.drop (j-i))+1 := by
  induction w generalizing i z with
  | nil => rfl
  | cons b w ih =>
    cases z with
    | nil => rfl
    | cons c z =>
      by_cases h : b=c
      · simp only [scan,dist,h,↓reduceIte]
        have t := ih (i+1) z
        cases f : scan (i+1) w z with
        | none => rw [f] at t; exact t
        | some x =>
          obtain ⟨j,v⟩ := x
          rw [f] at t
          obtain ⟨high,l,d⟩ := t
          exact ⟨by omega,by simp; omega,by rw [show j-i=j-(i+1)+1 by omega,List.drop_succ_cons]; exact d⟩
      · simp [scan,dist,h]
theorem bound (zs : List Bits) (i : Nat) (w : Bits) (h : w.length < zs.length) :
    run i w zs = 1 := by
  induction zs generalizing i w with
  | nil => simp at h
  | cons z zs ih =>
    rw [run]
    cases f : scan i w (z.drop i) with
    | none => rfl
    | some x =>
      obtain ⟨j,v⟩ := x
      have t := spec i w (z.drop i)
      rw [f] at t
      obtain ⟨_,l,_⟩ := t
      exact ih j v (by simp only [List.length_cons] at h; omega)
theorem threshold (n i : Nat) (w z : Bits) :
    run i w (List.replicate n z) = if dist w (z.drop i) < n then 1 else 0 := by
  induction n generalizing i w with
  | zero => simp [run]
  | succ n ih =>
    rw [List.replicate_succ,run]
    have t := spec i w (z.drop i)
    cases f : scan i w (z.drop i) with
    | none => rw [f] at t; simp [show dist w (z.drop i) = 0 from t]
    | some x =>
      obtain ⟨j,v⟩ := x
      rw [f] at t
      obtain ⟨hh,_,d⟩ := t
      rw [List.drop_drop] at d
      rw [show i+(j-i)=j by omega] at d
      simp only [ih,d,Nat.succ_lt_succ_iff]
def init (w : Bits) (zs : List Bits) :=
  Routes60.seed (flag 1) (flag 0) (L (rails w)) (rows (2*w.length) zs)
theorem head (w : Bits) (zs : List Bits) (pos : zs ≠ [])
    (len : ∀ z ∈ zs, List.length z = w.length) (r : W) :
    Hit Steps (target (run 0 w zs)) (plug (init w zs) r) := by
  obtain ⟨x,_,g⟩ := rounds (u:=init w zs) (k:=2*w.length) zs 0 w (by simpa) (by simp)
    (.inr pos) (start _ _ _ _)
  obtain ⟨l,v⟩ := g r
  have j := sound v
  rw [treeSp,treeSp] at j
  exact ⟨x::l,j⟩

theorem output (w : Bits) (zs : List Bits) (pos : zs ≠ [])
    (len : ∀ z ∈ zs, List.length z = w.length) (r : W) (j : Nat) :
    Hit Serial (target j) (plug (init w zs) r) ↔ mark j = mark (run 0 w zs) := by
  have b := head w zs pos len r
  rw [serialHit (rigid j)]
  constructor
  · intro p
    exact unique ((reflectHit (rigid j)).mpr p) ((reflectHit (rigid _)).mpr b)
  · intro p
    unfold target at b ⊢
    rw [p]
    exact b

theorem closed (w : Bits) (zs : List Bits) : Indexed.pure (init w zs) = true := by
  let p := flag 1
  let q := flag 0
  have hp : Indexed.pure p = true := by decide
  have hq : Indexed.pure q = true := by decide
  have add (a x : Term) (ha : Indexed.pure a = true) (hx : Indexed.pure x = true) :
      Indexed.pure (cell a x) = true := by
    simp only [cell,delta,t,Indexed.pure,ha,hx]; decide
  have aa : Indexed.pure a0 = true := by decide
  have ll (v : Bits) : Indexed.pure (cells (L v) p) = true := by
    induction v with
    | nil => exact hp
    | cons b v ih =>
      cases b
      · exact add b0 _ (by decide) ih
      · exact add g0 _ (by decide) (add b0 _ (by decide) ih)
  have pay (i : Nat) (x : Term) (h : Indexed.pure x = true) :
      Indexed.pure (make (ls i) x) = true := by
    induction i generalizing x with
    | zero => exact h
    | succ i ih =>
      apply ih (install x (row b0))
      simp only [row,install,Indexed.pure,h]; decide
  have pad (i : Nat) (r : Wd) (h : Indexed.pure (cells r q) = true) :
      Indexed.pure (cells (Indexed.os i ++ r) q) = true := by
    induction i with
    | zero => exact h
    | succ i ih => exact add a0 _ aa ih

  have rr (i : Nat) (v : Bits) (r : Wd) (h : Indexed.pure (cells r q) = true) :
      Indexed.pure (cells (Branch.R i v ++ r) q) = true := by
    induction v with
    | nil => exact h
    | cons b v ih =>
      cases b
      · simp only [Branch.R,List.flatMap_cons,slot,List.cons_append,List.append_assoc]
        exact add (loan i) _ (pay i pop (by decide)) (pad i (a0::(Branch.R i v ++ r)) (add a0 _ aa ih))
      · exact add a0 _ aa ih
  have all (i : Nat) : Indexed.pure (cells (rows i zs) q) = true := by
    induction zs with
    | nil => exact hq
    | cons z zs ih => exact rr i (rails z) _ (add a0 _ aa ih)
  change Indexed.pure (Routes60.seed p q (L (rails w)) (rows (2*w.length) zs)) = true
  simp only [Routes60.seed,plain,t,Indexed.pure,ll,all]
  decide
#print axioms closed
#print axioms output
#print axioms threshold
#print axioms bound
def pattern (m : Nat) (v : Bits) : List Bits := v.map fun b => List.replicate m (!b)
theorem subseq (v w : Bits) (i m : Nat) (e : m=i+w.length) :
    run i w (pattern m v) = 0 ↔ v.Sublist w := by
  induction v generalizing i w with
  | nil => simp [pattern,run]
  | cons b v ih =>
    induction w generalizing i with
    | nil => simp [pattern,run,scan]
    | cons c w inner =>
      have t := inner (i+1) (by simp only [List.length_cons] at e; omega)
      have h : m-i=w.length+1 := by simp only [List.length_cons] at e; omega
      change run i (c::w) (List.replicate m (!b)::pattern m v) = 0 ↔ _
      rw [run,List.drop_replicate,h,List.replicate_succ,scan]
      by_cases d : b=c
      · subst c
        rw [List.cons_sublist_cons]
        have ne : b ≠ !b := by cases b <;> decide
        simp only [ne,↓reduceIte]
        exact ih w (i+1) (by omega)
      · have eq : c = !b := by cases b <;> cases c <;> simp_all
        change run (i+1) w (List.replicate m (!b)::pattern m v) = 0 ↔ _ at t
        rw [run,List.drop_replicate,show m-(i+1)=w.length by omega] at t
        rw [List.sublist_cons_iff]
        simpa [eq,d] using t
theorem recognize (v w : Bits) (pos : v ≠ []) (r : W) :
    Hit Serial (target 0) (plug (init w (pattern w.length v)) r) ↔ v.Sublist w := by
  rw [output w _ (by simp [pattern,pos]) (by intro z hz; obtain ⟨b,_,rfl⟩ := List.mem_map.mp hz; simp)]
  rw [← subseq v w 0 w.length (by simp)]
  generalize run 0 w (pattern w.length v) = j
  match j with
  | 0 => simp
  | 1 => simp [mark]
  | _+2 => simp [mark]
#print axioms recognize
end Resume
