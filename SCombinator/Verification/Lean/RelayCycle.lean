import RelayFile
import RelayDecision

namespace Relay.Cycle
open Search (Bits)
open ROM (Machine little rename table record)
open Decision (St atRow)
variable {n : Nat}
def image (p : Fin n) (T : Machine n) (trailer : Bits) :=
  Search.file (table p T) ++ trailer
def config (s : Fin n) (r l : Bits) : Tape.Cfg n := ⟨s,Tape.top r,l,r.tail⟩
def scan (p s : Fin n) (r l data : Bits) :=
  atRow .scan [] r l (little (rename p s).val) data []
theorem initial (p : Fin n) (r data : Bits) :
    scan p p r [] data = atRow .scan [] r [] [] data [] := by
  simp [scan,rename,ROM.zero,little]

inductive Start (i : Bool) : St → Search.State → Prop where
  | empty (q l x) : Start i (atRow .scan [] [] l q x [])
      (Search.state .dec [] (i::false::q) x)
  | low (r q l x) : Start i (atRow .scan [] (false::r) l q x [])
      (Search.state .dec [] (i::false::q) x)
  | high (r q l x) : Start i (atRow .scan [] (true::r) l q x [])
      (Search.state .dec [] (i::true::q) x)

/-- One scan, one fork, the finite lookup and the finite decision.
    The read and left stacks stay unchanged throughout Search.Walk. -/
def Turn (i : Bool) (a b : St) :=
  ∃ t y x, Start i a t ∧ Search.Walk t (Search.state .choose y [] x) ∧
    Decision.Walk (atRow .choose y a.r a.l [] x []) b
theorem enter (i : Bool) (p s : Fin n) (r l x : Bits) :
    Start i (scan p s r l x)
      (Search.state .dec [] (i::Tape.top r::little (rename p s).val) x) := by
  cases r with
  | nil => exact .empty _ _ _
  | cons b r =>
    cases b
    · exact .low _ _ _ _
    · exact .high _ _ _ _

theorem step (p s z : Fin n) (T : Machine n) (trailer r l : Bits) (i w d : Bool)
    (h : T i s (Tape.top r) = some (z,w,d)) :
    let data := image p T trailer
    Turn i (scan p s r l data)
      (scan p z (Decision.newR w d r l) (Decision.newL w d l) data) := by
  intro data
  obtain ⟨y,x,v,g⟩ := ROM.locate p s T (Tape.top r) i trailer
  rw [h,record] at v g
  refine ⟨_,y,_,enter i p s r l data,g,?_⟩
  have move := Decision.advance w d (little (rename p z).val).reverse y r l x
  rw [List.reverse_reverse,List.append_assoc,← v] at move
  exact move

theorem stop (p s : Fin n) (T : Machine n) (trailer r l : Bits) (i : Bool)
    (h : T i s (Tape.top r) = none) :
    ∃ b, Turn i (scan p s r l (image p T trailer)) b ∧ b.p = .stop ∧
      b.out = LogProof.readTape ((config s r l).a :: (config s r l).right) := by
  obtain ⟨y,x,_,g⟩ := ROM.locate p s T (Tape.top r) i trailer
  rw [h,record] at g
  obtain ⟨t,a⟩ := Decision.absent r y l x
  refine ⟨_,⟨_,y,_,enter i p s r l _,g,a⟩,rfl,?_⟩
  cases r <;> rfl
theorem effect (s z : Fin n) (r l : Bits) (w d : Bool) :
    config z (Decision.newR w d r l) (Decision.newL w d l) =
    Tape.move (config s r l) z w d := by cases d <;> rfl

def Represents (p : Fin n) (data : Bits) (c : Tape.Cfg n) (a : St) :=
  ∃ s r l, c = config s r l ∧ a = scan p s r l data
theorem advance (p : Fin n) (T : Machine n) (trailer : Bits) (i : Bool)
    {c : Tape.Cfg n} {a : St} (r : Represents p (image p T trailer) c a)
    (h : T i c.q c.a ≠ none) :
    ∃ b, Turn i a b ∧ Represents p (image p T trailer) (Tape.next (T i) c) b := by
  obtain ⟨s,r,l,rfl,rfl⟩ := r
  change T i s (Tape.top r) ≠ none at h
  cases e : T i s (Tape.top r) with
  | none => exact (h e).elim
  | some a =>
    obtain ⟨z,w,d⟩ := a
    refine ⟨_,step p s z T trailer r l i w d e, z,Decision.newR w d r l,Decision.newL w d l,?_,rfl⟩
    change Tape.next (T i) (config s r l) = _
    rw [Tape.next]
    simp only [config,e]
    cases d <;> rfl

inductive Turns : Nat → St → St → Prop where
  | nil (s) : Turns 0 s s
  | step {n s t z} : Turn false s t → Turns n t z → Turns (n+1) s z

theorem prefixes (p : Fin n) (T : Machine n) (trailer : Bits) (k : Nat)
    {c : Tape.Cfg n} {a : St} (r : Represents p (image p T trailer) c a)
    (h : ∀ j, j<k → let t := Tape.trace (T false) c j; T false t.q t.a ≠ none) :
    ∃ b, Turns k a b ∧ Represents p (image p T trailer) (Tape.trace (T false) c k) b := by
  induction k generalizing c a with
  | zero => exact ⟨a,.nil _,r⟩
  | succ k ih =>
    obtain ⟨b,t,v⟩ := advance p T trailer false r (h 0 (by omega))
    obtain ⟨z,u,kz⟩ := ih v (fun j e => h (j+1) (by omega))
    exact ⟨z,.step t u,kz⟩

#print axioms Relay.Cycle.initial
#print axioms Relay.Cycle.enter
#print axioms Relay.Cycle.step
#print axioms Relay.Cycle.stop
#print axioms Relay.Cycle.effect
#print axioms Relay.Cycle.advance
#print axioms Relay.Cycle.prefixes
end Relay.Cycle
