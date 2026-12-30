import Replay
namespace Moving
open Head45 Head45.Term Return47 Routes60 Dir Indexed Preserve
set_option maxHeartbeats 15000000
set_option maxRecDepth 35000
def scan := op B (ls 5 ++ [g0])
def mark := op A (Indexed.os 7 ++ [loan 5])
def machine := Bank49.perm (install (retry scan) (rows mark))
def tape (w : Bits) := w.flatMap digit ++ (Indexed.os 4 ++ [b0,a0])
def marks : Nat → Wd
 | 0 => [a0]
 | i+1 => a0::loan 5::marks i
def buf (w : Bits) (i : Nat) := marks i ++ tape w
def seed (w : Bits) := o ⬝ plain machine (cells (buf w 0) S)
def Ready (w : Bits) (i : Nat) (x : Term) := Next x machine ∧ Right S (buf w i) x
variable {u p q x : Term} {w : Bits} {i : Nat} {l r : Wd}
theorem installMark (x : Term) :
    ∃ z, Go (mark ⬝ x) x (t z) ∧ Bank49.Back z x ∧ Via z (cell o (cell (loan 5) x)) := by
  refine ⟨resultAt 984 mark x,⟨984,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨25,fun _ => ⟨_,rfl⟩⟩,?_⟩
  exact ⟨fun _ => ⟨18,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨17,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨16,fun _ => ⟨_,rfl⟩⟩⟩
theorem offset (i n : Nat)
    (a : At u p q B (pending n l) ((marks i).tail ++ r)) :
    At u p q B (pending (n+i) l) r := by
  induction i generalizing n with
  | zero => exact a
  | succ i ih =>
    have e : pending (n+1) l = ls 4 ++ pending n l := by
      simp only [pending,ls,← List.append_assoc,← addLs]
      rw [show 3+4*(n+1)=4+(3+4*n) by omega]
    have j : marks i = a0 :: (marks i).tail := by cases i <;> rfl
    rw [marks,List.tail_cons,j,List.cons_append] at a
    have d : At u p q B (pending (n+1) l) ((marks i).tail ++ r) := by
      rw [e];exact lb (ra (loanB 5 a))
    rw [show n+(i+1)=n+1+i by omega];exact ih _ d
theorem cross (w : Bits) (i : Nat) (h : i ≤ w.length)
    (a : At u p q B (pending i [g0]) (tape w)) :
    ∃ z, At u p q C [] (action (w[i]?)::z) ∧ (w[i]? = none → z = [a0]) := by
  induction w generalizing i with
  | nil =>
    have f : i = 0 := by simpa using h
    subst i
    exact ⟨_,lg (ra (pair 3 a)),fun _ => rfl⟩
  | cons b w ih =>
    rw [tape,List.flatMap_cons,List.append_assoc] at a
    cases i with
    | zero =>
      cases b <;> exact ⟨_,lg (ra (pair 3 a)),by simp⟩
    | succ i =>
      have e : pending (i+1) [g0] = ls 7 ++ (ls (4*i) ++ [g0]) := by
        simp only [pending,ls,← List.append_assoc,← addLs]
        rw [show 3+4*(i+1)=7+4*i by omega]
      rw [e] at a
      have j : At u p q B (pending i [g0]) (tape w) := by
        unfold pending ls;rw [addLs 3,List.append_assoc];exact digitB b a
      exact ih i (by simpa using h) j
theorem readReturn (h : i ≤ w.length) (a : Right q (buf w i) x) :
    ∃ y z, Go (scan ⬝ x) (action (w[i]?)) y ∧
        Go (action (w[i]?) ⬝ y) x (t z) := by
  have j := act (w:=ls 5 ++ [g0]) (i:=B) (u:=scan ⬝ x)
    (show Go (scan ⬝ x) scan x from ⟨0,fun _ => ⟨_,rfl⟩⟩)
    (show Left x [] x from fun _ => ⟨0,fun _ => ⟨_,rfl⟩⟩) a
  have eq : buf w i = a0::((marks i).tail ++ tape w) := by cases i <;> rfl
  rw [eq] at j
  have g : At (scan ⬝ x) x q B (pending 0 [g0]) ((marks i).tail ++ tape w) :=
    lb (ra (lb (ca (rg (drainL 5 j)))))
  have f := offset i 0 g
  rw [Nat.zero_add] at f
  obtain ⟨r,⟨j1,g1,l,k,d0,b⟩,ez⟩ := cross w i h f
  let v := view k (e j1)
  have f1 : Go (scan ⬝ x) (action (w[i]?)) v :=
    (g1.thenGo (d0.re j1)).thenGo ⟨3,fun _ => ⟨_,rfl⟩⟩
  have lv : Left x [] v := passL (show Next v j1 from fun _ => ⟨6,fun _ => ⟨_,rfl⟩⟩) l
  have rv : Via v j1 := ⟨fun _ => ⟨15,fun _ => ⟨_,rfl⟩⟩,
    fun _ => ⟨13,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩⟩
  have rhs : Right q (action (w[i]?)::r) v := ⟨k,rv.chain d0,b⟩
  have a0' : Go (action (w[i]?) ⬝ v) (action (w[i]?)) v := ⟨0,fun _ => ⟨_,rfl⟩⟩
  have done : ∃ t0, At (action (w[i]?) ⬝ v) x q A [] t0 := by
    cases t0 : w[i]? with
    | none =>
      rw [t0] at a0' rhs
      rw [ez t0] at rhs
      exact ⟨_,ra (rb (act (i:=B) (w:=[]) a0' lv rhs))⟩
    | some c =>
      rw [t0] at a0' rhs
      cases c with
      | true => exact ⟨_,act (i:=A) (w:=[]) a0' lv rhs⟩
      | false =>
        have a1 := act (w:=Indexed.os 5 ++ [loan 4]) (i:=A) a0' lv rhs
        have m := left (w:=ls 4) (i:=B) (zerosL 5 a1)
        exact ⟨_,ra (pair 4 (drainL 4 m))⟩
  obtain ⟨_,y,m,n,_⟩ := done
  exact ⟨v,y,f1,m.thenGo (n y)⟩
theorem turn (h : i ≤ w.length) (r : Ready w i x) :
    ∃ a b c z, Pre 83 (machine ⬝ t x) scan (first scan (K mark (Bank49.relay x))) ∧
       Go (scan ⬝ first scan (K mark (Bank49.relay x))) (action (w[i]?)) a ∧
       Go (action (w[i]?) ⬝ a) scan b ∧ Go (scan ⬝ b) (action (w[i]?)) c ∧
       Go (action (w[i]?) ⬝ c) machine (t z) ∧ Ready w (i+1) z := by
  let s0 := Bank49.relay x
  let k := K mark s0
  have v : Via s0 x := ⟨fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩,
    fun _ => ⟨10,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩⟩
  have a : Right S (buf w i) k := passR (kv mark s0) (passR v r.2)
  obtain ⟨j,l,g,b⟩ := readReturn h (passR (fwd scan k) a)
  obtain ⟨c,m,d0,e0⟩ := readReturn h (passR (hv k l) a)
  let y := Bank49.H s0 m
  have f : Go (Bank49.H k l ⬝ t m) mark y := ⟨20,fun _ => ⟨_,rfl⟩⟩
  have back : Next y machine := fun t0 =>
    (show Go (y ⬝ t t0) x (t t0) from ⟨20,fun _ => ⟨_,rfl⟩⟩).thenGo (r.1 t0)
  obtain ⟨z,j0,b1,v1⟩ := installMark y
  have d : Right S (buf w (i+1)) (cell o (cell (loan 5) y)) :=
    ⟨_,ident _,_,ident _,passR (hv s0 m) (passR v r.2)⟩
  exact ⟨j,Bank49.H k l,c,z,fun _ => ⟨_,rfl⟩,g,b.thenGo ⟨_,again _ _ _⟩,d0,
    ((e0.thenGo f).thenGo j0).thenGo (back z),fun t0 => (b1 t0).thenGo (back t0),passR v1 d⟩
theorem advance (w : Bits) (i : Nat) (h : i ≤ w.length + 1) :
    ∃ x m, 83*i ≤ m ∧ Pre m (seed w) machine (t x) ∧ Ready w i x := by
  induction i with
  | zero =>
    have a := pushR (buf w 0) (show Right S [] S from ident _)
    rw [List.append_nil] at a
    exact ⟨plain machine (cells (buf w 0) S),10,by omega,fun _ => ⟨_,rfl⟩,plainT _ _,passR (plainVia _ _) a⟩
  | succ i ih =>
    obtain ⟨x,m,l,f,r⟩ := ih (by omega)
    obtain ⟨a,b,c,z,g,j,k,d0,e0,s0⟩ := turn (by omega) r
    obtain ⟨n,t0⟩ := ((j.thenGo k).thenGo d0).thenGo e0
    exact ⟨z,m+83+n,by omega,timed (timed f g) t0,s0⟩
theorem closed (w : Bits) : Indexed.pure (seed w) = true := by
  have aux (v : Bits) : Indexed.pure (cells (tape v) S) = true := by
    induction v with
    | nil => decide
    | cons b v ih =>
      rw [tape,List.flatMap_cons,List.append_assoc]
      have f (m : Wd) : Indexed.pure (cells (m ++ tape v) S) =
           Indexed.pure (cells m S) := by
        induction m with
        | nil => exact ih
        | cons a m i => simp only [List.cons_append,cells,cell,t,Indexed.pure,i]
      change Indexed.pure (cells (digit b ++ tape v) S) = true
      rw [f]; cases b <;> decide
  change Indexed.pure (o ⬝ plain machine (cell a0 (cells (tape w) S))) = true
  simp only [plain,cell,t,Indexed.pure,aux,Bool.and_true];decide
#print axioms turn
#print axioms advance
#print axioms closed
end Moving
