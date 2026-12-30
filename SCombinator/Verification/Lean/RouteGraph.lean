import RouteCycle
namespace RouteCPU
open RouteSerial PostBridge
open Tape (top TM Cfg move trace next)
open LogProof (readTape Result)
open ReadoutH (frame)
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
variable {n : Nat} {M : TM n} {p : Fin n} {c : Cfg n} {s : State} {w : Bits}

def beginState (code : Bits) : State := ⟨0,code,[],[],[],[],[],[]⟩
def Graph (code w : Bits) := ∃ i t, Steps (beginState code) i t ∧ Halt t w
def Runs (s : State) := ∀ k, ∃ t i, k ≤ i ∧ Steps s i t
def raw (x : Bits) := x.flatMap (fun b => [true,b])
theorem mark (x : Bits) :
   feed (raw x) = feed (frame x) ∧ (raw x).length=2*x.length := by
  induction x with
  | nil => exact ⟨funext (by intro i; cases i <;> rfl),rfl⟩
  | cons b x ih =>
    change feed (true::b::raw x) = feed (true::b::frame x) ∧ (true::b::raw x).length=2*(b::x).length
    constructor
    · rw [feed,feed,ih.1]; rfl
    · simp only [List.length_cons,ih.2]; omega

theorem loader (M : TM n) (p : Fin n) (x : Bits) :
   ∃ s, Steps (beginState (serialize M p x)) (3*x.length+1) s ∧
     AtScan M p (Contract.input p (frame x)) s := by
  have g := load (rom M p) [] [] [] [] [] [] x.reverse
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at g
  refine ⟨_,g,raw x,[],rfl,?_,?_,?_,by simp⟩
  · rw [(mark x).1]; cases x <;> rfl
  · simp [Contract.input,framing,(mark x).2]
  · change 0 = (perm p p).val
    rw [start]; rfl

theorem costFrom (h : AtScan M p c s) (i : Nat)
    (endAt : M (trace M c i).q (trace M c i).a = none) :
    ∃ k t, k ≤ 10*((rom M p).length+1)*(i+1)+c.right.length+i ∧
      Steps s k t ∧ Halt t (readTape ((trace M c i).a::(trace M c i).right)) := by
  induction i generalizing c s with
  | zero =>
    obtain ⟨_,_,_,a,b,d⟩ := stop h endAt
    exact ⟨_,_,by simpa using a,b,d⟩
  | succ i ih =>
    rw [trace] at endAt ⊢
    cases e : M c.q c.a with
    | none =>
      have u : next M c = c := by simp [next,e]
      rw [u] at endAt ⊢
      obtain ⟨k,t,g,d,f⟩ := ih h endAt
      rw [Nat.mul_succ (10*_ ) (i+1)]
      exact ⟨k,t,by omega,d,f⟩
    | some a =>
      obtain ⟨j,b,d⟩ := a
      have u : next M c = move c j b d := by simp [next,e]
      rw [u] at endAt ⊢
      obtain ⟨_,_,_,price,step,y⟩ := cycle h e
      obtain ⟨_,_,bound,g,t⟩ := ih y endAt
      have e : (move c j b d).right.length ≤ c.right.length+1 := by cases d <;> simp [move] <;> omega
      rw [Nat.mul_succ (10*_) (i+1)]
      exact ⟨_,_,by omega,step.cat g,t⟩

theorem unbounded (h : AtScan M p c s) (v : ¬∃ w, Result M c w) : Runs s := by
  intro k
  induction k generalizing c s with
  | zero => exact ⟨_,0,by omega,.nil _⟩
  | succ k ih =>
    cases e : M c.q c.a with
    | none => exact (v ⟨_,0,e,rfl⟩).elim
    | some a =>
      obtain ⟨j,b,d⟩ := a
      obtain ⟨_,_,cost,_,step,y⟩ := cycle h e
      have f : ¬∃ w, Result M (move c j b d) w := by
        rintro ⟨w,i,g⟩
        apply v
        refine ⟨w,i+1,?_⟩
        rw [trace,show next M c = move c j b d by simp [next,e]]
        exact g
      obtain ⟨_,_,bound,g⟩ := ih y f
      exact ⟨_,_,by omega,step.cat g⟩

def source (M : TM n) (p : Fin n) (x : Bits) := Result M (Contract.input p (frame x))
theorem validations (M : TM n) (p : Fin n) (x : Bits) (i : Nat)
    (endAt : let c := trace M (Contract.input p (frame x)) i
             M c.q c.a = none ∧ readTape (c.a::c.right) = w) :
   ∃ k t, k ≤ 14*((serialize M p x).length+1)*(i+1) ∧
     Steps (beginState (serialize M p x)) k t ∧ Halt t w := by
  obtain ⟨_,loader,h⟩ := loader M p x
  obtain ⟨k,t,cost,g,f⟩ := costFrom h i endAt.1
  rw [endAt.2] at f
  refine ⟨_,t,?_,loader.cat g,f⟩
  have a : (serialize M p x).length = 2*x.length+1+(rom M p).length := by
    rw [serialize,List.length_append,framing,List.length_reverse]
  have b : (Contract.input p (frame x)).right.length = 2*x.length := by simp [Contract.input,framing]
  have z := Nat.mul_le_mul_right (i+1) (show (rom M p).length+1 ≤ (serialize M p x).length+1 by omega)
  have l := Nat.mul_le_mul_right (i+1) (show 1 ≤ (serialize M p x).length+1 by omega)
  rw [Nat.one_mul] at l
  have m := Nat.mul_le_mul_left ((serialize M p x).length+1) (show 1 ≤ i+1 by omega)
  rw [Nat.mul_one] at m
  rw [Nat.mul_assoc 10] at cost
  rw [Nat.mul_assoc 14]
  omega

variable {x : Bits}
theorem forward (a : source M p x w) : Graph (serialize M p x) w := by
  obtain ⟨i,t⟩ := a
  obtain ⟨_,_,_,u,v⟩ := validations M p x i t
  exact ⟨_,_,u,v⟩
theorem diverges (a : ¬∃ w, source M p x w) : Runs (beginState (serialize M p x)) := by
  obtain ⟨_,d,h⟩ := loader M p x
  intro k
  obtain ⟨_,_,v,g⟩ := unbounded h a k
  exact ⟨_,_,by omega,d.cat g⟩
theorem graph (M : TM n) (p : Fin n) (x w : Bits) :
   source M p x w ↔ Graph (serialize M p x) w := by
  refine ⟨forward,?_⟩
  rintro ⟨i,t,g,f⟩
  by_cases a : ∃ w, source M p x w
  · obtain ⟨v,h⟩ := a
    obtain ⟨_,_,d,k⟩ := forward h
    have e := g.unique d (terminal f) (terminal k)
    rw [← f.2,e,k.2]
    exact h
  · obtain ⟨_,_,l,d⟩ := diverges a (i+1)
    have := (d.compare g (terminal f)).1
    omega
theorem post (P : PostBridge.P n) (p : Fin n) (x w : Bits) :
   PostBridge.Graph P p x w ↔ Graph (serialize (compile P) (base p) x) w :=
  (bridge P p x w).trans (graph _ _ _ _)

#print axioms loader
#print axioms validations
#print axioms diverges
#print axioms graph
#print axioms post
end RouteCPU
