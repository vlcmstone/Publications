import ReturnLog
namespace Replay
open Head45 Head45.Term Return47 Routes60 Dir Indexed Preserve
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
def scan := op B (ls 26 ++ [g0])
def bottom := [give 1]
def raw (es : Events) := program es ++ bottom
def archive (es : Events) := a0::(bill es ++ (Indexed.os 12 ++ b0::sep::raw es))
def machine := Bank49.perm (install (retry scan) (rows o))
def store (es : Events) := cells (sep :: raw es) machine
def seed (es : Events) := o ⬝ store es
def target (es : Events) := (history es)[jobs es]?
variable {u p q x : Term} {es : Events}
theorem boot (es : Events) :
    ∃ z, Go (seed es) machine (t z) ∧ Next z machine ∧ Right machine (archive es) z := by
  have a : Left machine [] machine := fun _ => ⟨0,fun _ => ⟨_,rfl⟩⟩
  have f := pushL (sep::raw es) a
  have j := pushR (sep::raw es) (show Right machine [] machine from ident _)
  rw [List.append_nil] at f j
  have t0 : At (seed es) machine machine A (sep::raw es) (sep::raw es) :=
    ⟨store es,⟨3,fun _ => ⟨_,rfl⟩⟩,f,j⟩
  have m := left (w:=Indexed.os 13 ++ [b0]) (i:=A) t0
  have v := ra (lb (zerosL 13 m))
  obtain ⟨z,g,b,c⟩ := giveA 1 (printAll es v)
  exact ⟨z,g.thenGo (b z),b,c⟩
theorem locate (h : valid es) (a : Right q (archive es) x) :
    ∃ z, At (scan ⬝ x) x q C [] (action (target es)::z) ∧
      (target es = none → z = raw es) := by
  have j := act (w:=ls 26 ++ [g0]) (i:=B) (u:=scan ⬝ x)
    (show Go (scan ⬝ x) scan x from ⟨0,fun _ => ⟨_,rfl⟩⟩)
    (show Left x [] x from fun _ => ⟨0,fun _ => ⟨_,rfl⟩⟩) a
  have v0 := lb (ra (lb (ca (rg (drainL 26 j)))))
  have ok0 : ok 0 es := by simpa [ok,valid] using h
  have v1 : At (scan ⬝ x) x q B (amt ((history es).length-jobs es) [g0])
      (Indexed.os 12 ++ b0::sep::raw es) := by
    simpa using settle es 0 ok0 (u:=scan ⬝ x) (q:=q) (p:=x) (l:=[g0])
      (r:=Indexed.os 12 ++ b0::sep::raw es) v0
  unfold amt ls at v1
  rw [show 24+4*((history es).length-jobs es) = 12+(12+4*((history es).length-jobs es)) by omega,
    addLs 12,List.append_assoc] at v1
  have m := rightStep (w:=Indexed.os 13 ++ [b0]) (i:=A) (rb (pair 12 v1))
  have f : At (scan ⬝ x) x q A (ls (12+4*((history es).length-jobs es)) ++ [g0])
      (Indexed.os 12 ++ b0::raw es) := ra (lb (zerosL 13 m))
  have v := h es [] (by simp)
  have rev : history es.reverse = (history es).reverse := List.filterMap_reverse
  unfold target
  cases eq : (history es).length - jobs es with
  | zero =>
    rw [eq] at f
    rw [List.getElem?_eq_none (by omega)]
    exact ⟨_,lg (ra (pair 11 (lb f))),fun _ => rfl⟩
  | succ n =>
    rw [eq,show 12+4*(n+1)=1+(12+(3+4*n)) by omega] at f
    unfold ls at f
    rw [addLs 1,addLs 12,List.append_assoc,List.append_assoc] at f
    have j1 : At (scan ⬝ x) x q B (pending n [g0]) (es.reverse.flatMap token ++ bottom) :=
      rb (pair 12 (lb f))
    obtain ⟨b,z,t,k⟩ := Indexed.skip es.reverse n (by rw [rev,List.length_reverse];omega) j1
    rw [rev,List.getElem?_reverse (by omega),show (history es).length-1-n=jobs es by omega] at t
    rw [t]
    cases b <;> exact ⟨_,lg k,by simp⟩
theorem finish {z : Wd} (ez : target es = none → z = raw es)
    (a : Go u (action (target es)) p) (l : Left x [] p) (b0r : Right q (action (target es)::z) p) :
    ∃ r, At u x q A [] r := by
  cases t0 : target es with
  | none =>
    rw [t0] at a b0r; rw [ez t0] at b0r
    have j : At u x q B [] (raw es) := rb (act (i:=B) (w:=[]) a l b0r)
    unfold raw program at j
    generalize es.reverse = ws at j
    cases ws with
    | nil => exact ⟨_,giveB 1 j⟩
    | cons c w =>
      cases c with
      | none => exact ⟨_,giveB 1 j⟩
      | some b => exact ⟨_,ra j⟩
  | some b =>
    rw [t0] at a b0r
    cases b with
    | true => exact ⟨_,act (i:=A) (w:=[]) a l b0r⟩
    | false =>
      have f := act (w:=Indexed.os 5 ++ [loan 4]) (i:=A) a l b0r
      have m := left (w:=ls 4) (i:=B) (zerosL 5 f)
      exact ⟨_,ra (pair 4 (drainL 4 m))⟩
theorem readReturn (h : valid es) (a : Right q (archive es) x) :
    ∃ y z, Go (scan ⬝ x) (action (target es)) y ∧
        Go (action (target es) ⬝ y) x (t z) := by
  obtain ⟨r,⟨j,g,l,k,d0,b⟩,ez⟩ := locate h a
  let v := view k (e j)
  have f : Go (scan ⬝ x) (action (target es)) v := (g.thenGo (d0.re j)).thenGo ⟨3,fun _ => ⟨_,rfl⟩⟩
  have lv : Left x [] v := passL (show Next v j from fun _ => ⟨6,fun _ => ⟨_,rfl⟩⟩) l
  have rv : Via v j := ⟨fun _ => ⟨15,fun _ => ⟨_,rfl⟩⟩,
    fun _ => ⟨13,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩⟩
  have rhs : Right q (action (target es)::r) v := ⟨k,rv.chain d0,b⟩
  obtain ⟨_,y,m,n,_⟩ := finish ez (show Go (action (target es) ⬝ v) (action (target es)) v
    from ⟨0,fun _ => ⟨_,rfl⟩⟩) lv rhs
  exact ⟨v,y,f,m.thenGo (n y)⟩
def Ready (es : Events) (x : Term) := Next x machine ∧ Right machine (archive es) x
theorem turn (h : valid es) (r : Ready es x) :
    ∃ a b c z, Pre 83 (machine ⬝ t x) scan (first scan (K o (Bank49.relay x))) ∧
       Go (scan ⬝ first scan (K o (Bank49.relay x))) (action (target es)) a ∧
       Go (action (target es) ⬝ a) scan b ∧ Go (scan ⬝ b) (action (target es)) c ∧
       Go (action (target es) ⬝ c) machine (t z) ∧ Ready es z := by
  let w := Bank49.relay x
  let k := K o w
  have v : Via w x := ⟨fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩,
    fun _ => ⟨10,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩⟩
  have a : Right machine (archive es) k := passR (kv o w) (passR v r.2)
  obtain ⟨j,l,g,b⟩ := readReturn h (passR (fwd scan k) a)
  obtain ⟨c,m,d0,e0⟩ := readReturn h (passR (hv k l) a)
  let z := Bank49.H w m
  have f : Go (Bank49.H k l ⬝ t m) x (t z) := ⟨43,fun _ => ⟨_,rfl⟩⟩
  have back : Next z machine := fun i =>
    (show Go (z ⬝ t i) x (t i) from ⟨20,fun _ => ⟨_,rfl⟩⟩).thenGo (r.1 i)
  exact ⟨j,Bank49.H k l,c,z,fun _ => ⟨_,rfl⟩,g,b.thenGo ⟨_,again _ _ _⟩,d0,
    (e0.thenGo f).thenGo (r.1 z),back,passR (hv w m) (passR v r.2)⟩
theorem forever (es : Events) (h : valid es) (n : Nat) :
    ∃ x m, 83*n ≤ m ∧ Pre m (seed es) machine (t x) ∧ Ready es x := by
  induction n with
  | zero =>
    obtain ⟨x,⟨m,f⟩,a,b⟩ := boot es
    exact ⟨x,m,Nat.zero_le _,f,a,b⟩
  | succ n ih =>
    obtain ⟨x,m,l,f,r⟩ := ih
    obtain ⟨a,b,c,z,g,i,j,k,d0,e0⟩ := turn h r
    obtain ⟨w,p0⟩ := ((i.thenGo j).thenGo k).thenGo d0
    exact ⟨z,m+83+w,by omega,timed (timed f g) p0,e0⟩
theorem closed (es : Events) : Indexed.pure (seed es) = true := by
  have aux (w : Events) : Indexed.pure (cells (w.flatMap token ++ bottom) machine) = true := by
    induction w with
    | nil => decide
    | cons a w ih =>
      rw [List.flatMap_cons]
      have f (m : Wd) : Indexed.pure (cells (m ++ (w.flatMap token ++ bottom)) machine) =
           Indexed.pure (cells m S) := by
        induction m with
        | nil => exact ih
        | cons a m i => simp only [List.cons_append,cells,cell,t,Indexed.pure,i]
      rw [List.append_assoc,f]
      cases a with
      | none => decide
      | some b => cases b <;> decide
  simp only [seed,store,raw,program,cells,cell,t,Indexed.pure,aux,Bool.and_true];decide
#print axioms turn
#print axioms forever
#print axioms closed
end Replay
