import Once
namespace PostBridge
open Tape LogProof
variable {n : Nat}
inductive Act
 | move (right : Bool)
 | write (bit : Bool)
abbrev P (n : Nat) := Fin n → Bool → Option (Fin n × Act)
abbrev Stream := Nat → Bool
def more (b : Bool) (s : Stream) : Stream
 | 0 => b
 | i+1 => s i
def rest (s : Stream) : Stream := fun i => s (i+1)
def feed : List Bool → Stream
 | [] => fun _ => false
 | b::t => more b (feed t)
theorem hd (l : List Bool) : feed l 0 = top l := by cases l <;> rfl
theorem tl (l : List Bool) : rest (feed l) = feed l.tail := by cases l <;> rfl
def reads (s : Stream) : List Bool → Prop
 | [] => s 0 = false
 | b::y => s 0 = true ∧ s 1 = b ∧ reads (rest (rest s)) y
theorem reading (l y : List Bool) : reads (feed l) y ↔ readTape l = y := by
 induction y generalizing l with
 | nil =>
   match l with
   | [] | false::_ => simp [reads,feed,more,readTape]
   | [true] | true::_::_ => simp [reads,feed,more,readTape]
 | cons b y ih =>
   rw [reads,tl,tl,ih]
   match l with
   | [] | false::_ | [true] | true::_::_ => simp [feed,more,readTape]
inductive Eval (M : P n) (y : List Bool) : Fin n → Bool → Stream → Stream → Prop
 | halt {q a l r} : M q a = none → reads (more a r) y → Eval M y q a l r
 | put {q a l r p b} : M q a = some (p,.write b) → Eval M y p b l r → Eval M y q a l r
 | right {q a l r p} : M q a = some (p,.move true) →
     Eval M y p (r 0) (more a l) (rest r) → Eval M y q a l r
 | left {q a l r p} : M q a = some (p,.move false) →
     Eval M y p (l 0) (rest l) (more a r) → Eval M y q a l r
def base (q : Fin n) : Fin (n+n) := ⟨q.val,by omega⟩
def aux (q : Fin n) : Fin (n+n) := ⟨n+q.val,by omega⟩
def compile (M : P n) : TM (n+n) := fun q a =>
 if h : q.val < n then
   (M ⟨q.val,h⟩ a).map fun (p,z) =>
     match z with
     | .move d => (base p,a,d)
     | .write b => (aux p,b,true)
 else some (base (⟨q.val-n,by omega⟩ : Fin n),a,false)
theorem normal (M : P n) (q : Fin n) (a : Bool) :
 compile M (base q) a = (M q a).map (fun (p,z) =>
   match z with
   | .move d => (base p,a,d)
   | .write b => (aux p,b,true)) := by
 unfold compile
 rw [dite_eq_left (show (base q).val < n from q.isLt)]
 rfl
theorem back (M : P n) (q : Fin n) (a : Bool) :
 compile M (aux q) a = some (base q,a,false) := by
 unfold compile
 rw [dite_eq_right (show ¬(aux q).val < n by simp [aux])]
 simp [aux,base]
def endAt (M : P n) (y : List Bool) (q : Fin (n+n)) (a : Bool) (l r : List Bool) (i : Nat) :=
 let c := trace (compile M) ⟨q,a,l,r⟩ i
 compile M c.q c.a = none ∧ readTape (c.a::c.right) = y
variable {M : P n} {q p : Fin n} {a b : Bool} {l r y : List Bool}
theorem advance {i : Nat} {s t : Fin (n+n)} {d : Bool}
 (h : compile M s a = some (t,b,d)) :
 endAt M y s a l r (i+1) ↔
 if d then endAt M y t (top r) (b::l) r.tail i else endAt M y t (top l) l.tail (b::r) i := by
 cases d <;> simp [endAt,trace,next,h,move]
theorem writeStep (h : M q a = some (p,.write b)) (i : Nat) :
 endAt M y (base q) a l r (i+2) ↔ endAt M y (base p) b l (top r::r.tail) i := by
 have g : compile M (base q) a = some (aux p,b,true) := by rw [normal,h]; rfl
 rw [advance g,ite_eq_left rfl,advance (back M p _),ite_eq_right (by decide)]
 rfl
theorem padded (r : List Bool) : feed (top r :: r.tail) = feed r := by
 cases r with
 | nil => funext i; cases i <;> rfl
 | cons => rfl
theorem reflect (i : Nat) (h : endAt M y (base q) a l r i) :
 Eval M y q a (feed l) (feed r) := by
 induction i using Nat.strongRecOn generalizing q a l r with
 | ind i ih =>
   cases z : M q a with
   | none =>
     apply Eval.halt z
     apply (reading (a::r) y).mpr
     have k : trace (compile M) ⟨base q,a,l,r⟩ i = ⟨base q,a,l,r⟩ := by
       clear ih h
       induction i <;> simp_all [trace,next,normal]
     unfold endAt at h
     rw [k] at h
     exact h.2
   | some t =>
     obtain ⟨p,d⟩ := t
     cases i with
     | zero => simp [endAt,trace,normal,z] at h
     | succ i =>
       cases d with
       | move d =>
         have k : compile M (base q) a = some (base p,a,d) := by rw [normal,z]; rfl
         rw [advance k] at h
         cases d
         · apply Eval.left z
           rw [hd,tl]
           exact ih i (by omega) h
         · apply Eval.right z
           rw [hd,tl]
           exact ih i (by omega) h
       | write b =>
         apply Eval.put z
         cases i with
         | zero =>
           have k : compile M (base q) a = some (aux p,b,true) := by rw [normal,z]; rfl
           rw [advance k] at h
           simp [endAt,trace,back] at h
         | succ i =>
           rw [writeStep z] at h
           have e := ih i (by omega) h
           rwa [padded] at e
theorem realize {L R : Stream} (e : Eval M y q a L R) (hl : L = feed l) (hr : R = feed r) :
 ∃ i, endAt M y (base q) a l r i := by
 induction e generalizing l r with
 | halt h g =>
   subst_vars
   exact ⟨0,by simpa [endAt,trace,normal,h] using (reading (_::r) y).mp g⟩
 | put h _ ih =>
   obtain ⟨i,f⟩ := ih hl (hr.trans (padded r).symm)
   exact ⟨i+2,(writeStep h i).mpr f⟩
 | @right q a _ _ p h _ ih =>
   subst_vars
   obtain ⟨i,f⟩ := ih (l:=a::l) rfl (tl r)
   have k : compile M (base q) a = some (base p,a,true) := by rw [normal,h]; rfl
   exact ⟨i+1,(advance k).mpr (by rw [hd] at f; exact f)⟩
 | @left q a _ _ p h _ ih =>
   subst_vars
   obtain ⟨i,f⟩ := ih (r:=a::r) (tl l) rfl
   have k : compile M (base q) a = some (base p,a,false) := by rw [normal,h]; rfl
   exact ⟨i+1,(advance k).mpr (by rw [hd] at f; exact f)⟩
def Graph (M : P n) (q : Fin n) (x y : List Bool) :=
 let s := feed (ReadoutH.frame x)
 Eval M y q (s 0) (fun _ => false) (rest s)
theorem bridge (M : P n) (q : Fin n) (x y : List Bool) :
 Graph M q x y ↔ Result (compile M) (Contract.input (base q) (ReadoutH.frame x)) y := by
 unfold Graph
 dsimp only
 rw [hd,tl]
 exact ⟨fun h => realize h (l:=[]) rfl rfl,fun ⟨i,h⟩ => reflect (l:=[]) i h⟩
open Bare OutputGuard Free
theorem transfer (M : P n) (q : Fin n) (x y : List Bool) :
 let u := VaultSquare.seed (compile M) (base q) x
 (Graph M q x y ↔ ∃ i t, orbit u i = some t ∧ Dup t ∧ Durable.read t = y) ∧
 (Graph M q x y ↔ ∃ i t, LeftmostH.iter u i = some t ∧ Dup t ∧ Durable.read t = y) ∧
 (Graph M q x y ↔ ∃ t, Path u t ∧ Dup t ∧ Durable.read t = y) ∧
 (Graph M q x y → ∀ t v, Path u t → Dup t → Path t v → Durable.read v = y) := by
 obtain ⟨a,b,c,d,_⟩ := BareEvent.contract (compile M) (base q) x y
 have f := bridge M q x y
 exact ⟨f.trans a,f.trans b,f.trans c,fun g => d (f.mp g)⟩
#print axioms bridge
#print axioms transfer
end PostBridge
