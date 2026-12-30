import Dynamic
namespace Tiny
open Head45 Head45.Term Return47 Routes60 Reflection Multi Active Phase
set_option maxHeartbeats 6000000
def token (b : Bool) := if b then t S else Return47.s S
def mux (b : Bool) (y n : Term) := plain y n ⬝ token b
theorem seven (b : Bool) (y n : Term) : Pre 7 (mux b y n) (if b then y else n) (token b) := by
  cases b <;> exact fun _ => ⟨_,rfl⟩
theorem jump (b : Bool) (y n : Term) :
    ∃ z, Go (mux b y n) (if b then y else n) z := ⟨_,7,seven b y n⟩
def selectBit (v : Bits) : Bool := v.headD false
def compile : Branch.Plan → Term
 | .stop i => flag i
 | .compare v _ y n => mux (selectBit v) (compile y) (compile n)
variable {p i j : Nat} {a : Nat → Bits} {f : Nat → Nat}
theorem pureMux (b : Bool) (y n : Term) (h : Indexed.pure y = true)
    (k : Indexed.pure n = true) : Indexed.pure (mux b y n) = true := by
  cases b <;> simp only [mux,token,↓reduceIte,Bool.false_eq_true,plain,Return47.s,
    t,Indexed.pure,h,k] <;> decide
theorem clean (c : Branch.Plan) : Indexed.pure (compile c) = true := by
  induction c with
  | stop i => exact Branch.purePlan (.stop i)
  | compare v _ y n h k => exact pureMux _ _ _ h k
theorem go {u y : Term} {z : Term} {j : Nat} (h : Go u y z)
    (pass : ∀ l, Hit Steps (target j) (plug y l)) (r : W) :
    Hit Steps (target j) (plug u r) := by
  obtain ⟨_,path⟩ := h
  obtain ⟨l,v⟩ := path r
  have t := Return47.sound v
  rw [treeSp,treeSp] at t
  obtain ⟨k,e⟩ := pass (z::l)
  exact ⟨k,compose t e⟩
theorem head (p : Nat) (a : Nat → Bits) (f : Nat → Nat) (i : Nat) (s : State) (w : Bits) (r : W) :
    let c := Dynamic.tree p a f i s w
    Hit Steps (target (Branch.eval c)) (plug (compile c) r) := by
  induction w generalizing i s r with
  | nil => exact ⟨r,.refl _⟩
  | cons b w ih =>
    dsimp only [Dynamic.tree]
    split
    · exact ih _ _ _
    · have h := jump b (compile (Dynamic.tree p a f ((i+1)%p) (Dynamic.add p a s (a i)) w))
        (compile (Dynamic.tree p a f ((i+1)%p) s w))
      obtain ⟨z,k⟩ := h
      cases b
      · exact go k (ih _ _) r
      · exact go k (ih _ _) r
def seedT (p : Nat) (a : Nat → Bits) (f : Nat → Nat) (i : Nat) (w : Bits) :=
  compile (Dynamic.plan p a f i w)
theorem output (b : Budget p a f) (hi : i<p) (w : Bits) (r : W) :
    Hit Serial (target 1) (plug (seedT p a f i w) r) ↔ Strict.stops (Strict.source a p) (i,w) := by
  rw [← Dynamic.output b hi w r,Dynamic.seedD,Branch.output,serialHit (rigid 1)]
  have t := head p a f i (next p i w.length,[]) w r
  constructor
  · intro j
    exact unique ((reflectHit (rigid _)).mpr j) ((reflectHit (rigid _)).mpr t)
  · intro e
    change Hit Steps (target (Branch.eval (Dynamic.plan p a f i w))) (plug (seedT p a f i w) r) at t
    unfold target at t ⊢
    rw [e]
    exact t
def count (p : Nat) (a : Nat → Bits) : Nat → Bits → Nat
 | _,[] => 0
 | i,_::w => (if (a i).isEmpty then 0 else 1) + count p a ((i+1)%p) w
theorem timed (p : Nat) (a : Nat → Bits) (f : Nat → Nat) (i : Nat) (s : State) (w : Bits) (r : W) :
    let c := Dynamic.tree p a f i s w
    ∃ l, run (7*count p a i w) (spine (compile c) r) = some (spine (flag (Branch.eval c)) l) := by
  induction w generalizing i s r with
  | nil => exact ⟨r,rfl⟩
  | cons b w ih =>
    dsimp only [Dynamic.tree,count]
    split <;> rename_i h
    · simp only [Nat.zero_add]
      exact ih _ _ _
    · simp only [Nat.mul_add,Nat.mul_one]
      obtain ⟨l,g⟩ := seven b (compile (Dynamic.tree p a f ((i+1)%p) (Dynamic.add p a s (a i)) w))
        (compile (Dynamic.tree p a f ((i+1)%p) s w)) r
      change ∃ _, run _ (spine (mux b _ _) r) = _
      rw [seq,g]
      cases b <;> exact ih _ _ _
#print axioms timed
#print axioms output
#print axioms clean
def leaves : Branch.Plan → Nat
 | .stop _ => 1
 | .compare _ _ y n => leaves y + leaves n
theorem cost (p : Nat) (a : Nat → Bits) (f : Nat → Nat) (i : Nat) (s : State) (w : Bits) :
    leaves (Dynamic.tree p a f i s w) = 2^count p a i w := by
  induction w generalizing i s with
  | nil => rfl
  | cons b w ih =>
    rw [Dynamic.tree,count]
    split
    · rw [Nat.zero_add,ih]
    · rw [leaves,ih,ih,Nat.add_comm 1,Nat.pow_succ,Nat.mul_two]
#print axioms cost
end Tiny
