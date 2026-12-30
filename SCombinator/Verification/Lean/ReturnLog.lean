import Index
import Loop49
namespace Preserve
open Head45 Head45.Term Return47 Routes60 Indexed Bank49
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
def retry (g : Term) := install emit (rows g ++ [w,S,s S,S,d S])
def z69 (h y : Term) := d h ⬝ (d h ⬝ (S ⬝ s y ⬝ (S ⬝ (s S ⬝ d h) ⬝ s y)))
def first (g x : Term) := s x ⬝ z69 (K g x) (cap S (K g x))
theorem call (g x : Term) : Pre 74 (retry g ⬝ x) g (first g x) := fun _ => ⟨_,rfl⟩
theorem again (g x v : Term) : Pre 23 (first g x ⬝ t v) g (H x v) := fun _ => ⟨_,rfl⟩
theorem fwd (g x : Term) : Via (first g x) x :=
  ⟨fun _ => ⟨8,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨7,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨6,fun _ => ⟨_,rfl⟩⟩⟩
theorem hv (x v : Term) : Via (H x v) x :=
  ⟨fun _ => ⟨8,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨7,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨6,fun _ => ⟨_,rfl⟩⟩⟩
theorem kv (g x : Term) : Via (K g x) x :=
  ⟨fun _ => ⟨12,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨10,fun _ => ⟨_,rfl⟩⟩⟩
variable {x y u p h : Term} {n : Nat} {r : Wd}
def both (p h : Term) (n : Nat) (r : Wd) (x : Term) := D p h n x ∧ Right (cap p h) r x
theorem pass (f : Via y x) (a : both p h n r x) : both p h n r y :=
  ⟨forward f.rd a.1,passR f a.2⟩
theorem addOne (a : D p h n x) : D p h (n+1) (cell o x) := by
  intro v
  exact ⟨view x (d v),⟨13,fun _ => ⟨_,rfl⟩⟩,forward (fun _ => ⟨18,fun _ => ⟨_,rfl⟩⟩) a,vd x v⟩
theorem debt (a : D p h (n+1) x) : D p h n (cell (loan 1) x) := by
  have aux (v : Term) : ∃ j, Go (cell (loan 1) x ⬝ d v) (cell pop (view x (d v))) (t j) ∧ D p h n j := by
    let z := view x (d v)
    let m := cell pop z
    have f : Go (cell (loan 1) x ⬝ d v) m (d m) := ⟨34,fun _ => ⟨_,rfl⟩⟩
    have dx : D p h (n+1) z := forward (fun _ => ⟨18,fun _ => ⟨_,rfl⟩⟩) a
    obtain ⟨j,g,b,_⟩ := (show D p h (n+1) m from Bank49.skip dx) m
    have t0 := f.thenGo g
    exact ⟨j,t0,b⟩
  cases n with
  | zero =>
    intro v
    let z := view x (d v)
    obtain ⟨j,t0,b⟩ := aux v
    obtain ⟨w,z0⟩ := takeZero b z
    exact ⟨w,(t0.thenGo z0).thenGo ⟨9,fun _ => ⟨_,rfl⟩⟩⟩
  | succ n =>
    intro v
    let z := view x (d v)
    obtain ⟨j,t0,b⟩ := aux v
    obtain ⟨w,z0,c,t1⟩ := takeOne b z
    exact ⟨w,(t0.thenGo z0).thenGo (vd _ _ w),c,fun a => (t1 a).thenGo (vd _ _ a)⟩
def resultAt (m : Nat) (g x : Term) := lastArg m (g ⬝ x)
theorem post (x : Term) :
    ∃ z, Go (pay 1 ⬝ x) x (t z) ∧ Back z x ∧ Via z (cell (loan 1) x) := by
  refine ⟨resultAt 272 (pay 1) x,⟨272,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨25,fun _ => ⟨_,rfl⟩⟩,?_⟩
  exact ⟨fun _ => ⟨18,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨17,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨16,fun _ => ⟨_,rfl⟩⟩⟩
theorem refill (x : Term) :
    ∃ z, Go (give 3 ⬝ x) x (t z) ∧ Back z x ∧ Via z (rep o 3 x) := by
  refine ⟨resultAt 66 (give 3) x,⟨66,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩,?_⟩
  exact ⟨fun _ => ⟨33,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨30,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨27,fun _ => ⟨_,rfl⟩⟩⟩
def decCmd := retry (pay 1)
theorem once (a : both p h (n+1) r x) :
    ∃ z, Go (decCmd ⬝ x) x (t z) ∧ Back z x ∧ both p h n (loan 1::r) z := by
  obtain ⟨j,g,_⟩ := post (first (pay 1) x)
  obtain ⟨z,f,k,v⟩ := post (H x j)
  have m : Go (decCmd ⬝ x) (pay 1) (first (pay 1) x) := ⟨_,call _ _⟩
  have b := pass (hv x j) a
  exact ⟨z,((((m.thenGo g).thenGo ⟨_,again _ _ _⟩).thenGo f).thenGo (ht x j z)),
    fun i => (k i).thenGo (ht _ _ i),pass v ⟨debt b.1,_,ident _,b.2⟩⟩
def ctrl := install pop (rows decCmd ++ rows o ++ rows (give 3))
def loop := perm ctrl
def base (x : Term) := K decCmd (relay x)
def guard0 (x : Term) := K (give 3) (K o (base x))
theorem enterLoop (x : Term) : Pre 46 (loop ⬝ t x) (guard0 x) (d (guard0 x)) :=
  fun _ => ⟨_,rfl⟩
def Count (x : Term) := Back x loop
def State (n : Nat) (r : Wd) (x : Term) := Count x ∧ both loop S n r x
def bump : Nat → Nat | 0 => 3 | n+1 => n
def edit : Nat → Wd | 0 => os 3 | _+1 => [loan 1]
theorem step (a : State n r x) :
    ∃ z, Go (ctrl ⬝ relay x) loop (t z) ∧ State (bump n) (edit n ++ r) z := by
  have rv : Via (relay x) x := ⟨fun _ => ⟨11,fun _ => ⟨_,rfl⟩⟩,
    fun _ => ⟨10,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨9,fun _ => ⟨_,rfl⟩⟩⟩
  have bx := pass rv a.2
  have cx := pass (kv decCmd _) bx
  have dx := pass (kv o _) cx
  have gx := pass (kv (give 3) _) dx
  have start : Go (ctrl ⬝ relay x) (guard0 x) (d (guard0 x)) := ⟨43,fun _ => ⟨_,rfl⟩⟩
  cases n with
  | zero =>
    obtain ⟨w,j⟩ := gx.1 (guard0 x)
    let m := s (K o (base x)) ⬝ rho loop S w
    have d0 : Go (guard0 x ⬝ rho loop S w) (give 3) m := ⟨13,fun _ => ⟨_,rfl⟩⟩
    have mv : Via m (K o (base x)) := ⟨fun _ => ⟨8,fun _ => ⟨_,rfl⟩⟩,
      fun _ => ⟨7,fun _ => ⟨_,rfl⟩⟩,fun _ => ⟨6,fun _ => ⟨_,rfl⟩⟩⟩
    obtain ⟨z,g,k,v⟩ := refill m
    have b := pass mv dx
    exact ⟨z,(((start.thenGo j).thenGo d0).thenGo g).thenGo ⟨16,fun _ => ⟨_,rfl⟩⟩,
      fun i => (k i).thenGo ⟨16,fun _ => ⟨_,rfl⟩⟩,pass v ⟨addOne (addOne (addOne b.1)),pushR (os 3) b.2⟩⟩
  | succ n =>
    obtain ⟨v,j,_,_⟩ := gx.1 (guard0 x)
    let m := H (K o (base x)) v
    have d0 : Go (guard0 x ⬝ t v) (give 3) m := ⟨11,fun _ => ⟨_,rfl⟩⟩
    obtain ⟨z,g,_,_⟩ := refill m
    let a0 := H (base x) z
    let a1 := H (relay x) a0
    have f : Go (m ⬝ t z) decCmd a1 := ⟨43,fun _ => ⟨_,rfl⟩⟩
    have b : Back a1 loop := fun i => ((ht _ _ i).thenGo
      (show Go (relay x ⬝ t i) x (t i) from ⟨11,fun _ => ⟨_,rfl⟩⟩)).thenGo (a.1 i)
    obtain ⟨w,d1,k,c⟩ := once (pass (hv _ a0) bx)
    exact ⟨w,(((((start.thenGo j).thenGo d0).thenGo g).thenGo f).thenGo d1).thenGo (b w),
      fun i => (k i).thenGo (b i),c⟩
def enc : Option Bool → Wd
 | none => [loan 1]
 | some true => [o]
 | some false => [pop,o]
def tape (es : Events) := es.reverse.flatMap enc
def live (es : Events) := (history es).length - jobs es
def update (es : Events) := es ++ (if live es = 0 then [some true,some true,some true] else [none])
def start (es : Events) := cells (tape es) (cap loop S)
def initial (es : Events) := o ⬝ plain loop (start es)
theorem revInd {motive : Events → Prop} (es : Events) (nil : motive [])
    (append_singleton : ∀ l c, motive l → motive (l++[c])) : motive es := by
  have aux (w : Events) : motive w.reverse := by
    induction w with
    | nil => exact nil
    | cons c w ih => rw [List.reverse_cons];exact append_singleton _ _ ih
  simpa using aux es.reverse
theorem initD (es : Events) (h : valid es) :
    D loop S (live es) (start es) := by
  induction es using revInd with
  | nil => exact bank _ _ 0
  | append_singleton es c ih =>
    have v : valid es := by
      intro a b e
      exact h a (b++[c]) (by simp [e])
    have k := ih v
    have j := h (es++[c]) [] (by simp)
    have g := v es [] (by simp)
    have eq : start (es++[c]) = cells (enc c) (start es) := by
      cases c with
      | none => simp [start,tape,enc,cells]
      | some b => cases b <;> simp [start,tape,enc,cells]
    rw [eq]
    cases c with
    | none =>
      have f : live es = live (es++[none])+1 := by
        simp [live,history,jobs] at j ⊢;omega
      rw [f] at k
      exact debt k
    | some b =>
      have f : live (es++[some b]) = live es + 1 := by
        simp [live,history,jobs] at g ⊢;omega
      rw [f]
      cases b
      · exact Bank49.skip (addOne k)
      · exact addOne k
theorem advance (es : Events) (h : valid es) :
    valid (update es) ∧ live (update es) = bump (live es) ∧
    tape (update es) = edit (live es) ++ tape es := by
  have g := h es [] (by simp)
  unfold update
  cases e : live es with
  | zero =>
    simp only [↓reduceIte]
    refine ⟨addData es [true,true,true] h,?_,?_⟩
    · simp [live,history,jobs,bump] at e g ⊢;omega
    · simp [tape,enc,edit];rfl
  | succ n =>
    simp only [Nat.succ_ne_zero,↓reduceIte]
    refine ⟨appendOK es none h ?_,?_,?_⟩
    · simp [live,history,jobs] at e ⊢;omega
    · simp [live,history,jobs,bump] at e ⊢;omega
    · simp [tape,enc,edit]
theorem timed {i j : Nat} {s a b c d : Term}
   (h : Pre i s a b) (g : Pre j (a ⬝ b) c d) : Pre (i+j) s c d := by
 intro xs
 obtain ⟨ys,e⟩ := h xs
 obtain ⟨zs,f⟩ := g ys
 exact ⟨zs, by rw [seq,e]; exact f⟩
theorem forever (es : Events) (h : valid es) (n : Nat) :
    let w := Cursor.run update n es
    valid w ∧ ∃ x m, 3*n ≤ m ∧ Pre m (initial es) loop (t x) ∧ State (live w) (tape w) x := by
  induction n with
  | zero =>
    have a : Right (cap loop S) (tape es) (start es) := by
      have j := pushR (tape es) (show Right (cap loop S) [] (cap loop S) from ident _)
      rwa [List.append_nil] at j
    exact ⟨h,plain loop (start es),10,by omega,fun _ => ⟨_,rfl⟩,plainT _ _,
      pass (plainVia _ _) ⟨initD es h,a⟩⟩
  | succ n ih =>
    obtain ⟨g,x,m,l,f,s⟩ := ih
    obtain ⟨a,b,c⟩ := advance _ g
    obtain ⟨y,⟨j,k⟩,d⟩ := step s
    have e : Pre 3 (loop ⬝ t x) ctrl (relay x) := fun _ => ⟨_,rfl⟩
    refine ⟨a,y,m+3+j,by omega,timed (timed f e) k,?_⟩
    rw [Cursor.run,b,c];exact d
theorem closed (es : Events) : Indexed.pure (initial es) = true := by
  have aux (w : Events) : Indexed.pure (cells (w.flatMap enc) (cap loop S)) = true := by
    induction w with
    | nil => decide
    | cons a w ih =>
      rw [List.flatMap_cons]
      have f (m : Wd) : Indexed.pure (cells (m ++ w.flatMap enc) (cap loop S)) =
           Indexed.pure (cells m S) := by
        induction m with
        | nil => exact ih
        | cons a m i => simp only [List.cons_append,cells,cell,t,Indexed.pure,i]
      rw [f]
      cases a with
      | none => decide
      | some b => cases b <;> decide
  simp only [initial,plain,t,start,tape,Indexed.pure,aux,Bool.and_true];decide
#print axioms forever
#print axioms closed
end Preserve
