import RelayCycle
import Contract

namespace Relay
theorem Search.only {a b c} (u : Search.Walk a b) (v : Search.Walk a c)
    (e : Search.next b = none) (f : Search.next c = none) : b=c := by
  revert v e f
  induction u generalizing c with
  | nil =>
    intro v e f
    cases v with
    | nil => rfl
    | step _ h _ => rw [e] at h; contradiction
  | step _ h _ ih =>
    intro v e f
    cases v with
    | nil => rw [f] at h; contradiction
    | step _ j p => rw [h] at j; cases j; exact ih p e f
theorem Decision.only {a b c} (u : Decision.Walk a b) (v : Decision.Walk a c)
    (e : Decision.next b = none) (f : Decision.next c = none) : b=c := by
  revert v e f
  induction u generalizing c with
  | nil =>
    intro v e f
    cases v with
    | nil => rfl
    | step _ h _ => rw [e] at h; contradiction
  | step _ h _ ih =>
    intro v e f
    cases v with
    | nil => rw [f] at h; contradiction
    | step _ j p => rw [h] at j; cases j; exact ih p e f
end Relay

namespace Relay.Cycle
open Decision (St)
open Search (Bits)
open ROM (Machine)
variable {n : Nat} {p : Fin n} {T : Machine n} {trailer : Bits} {i : Bool} {a b c : St}

theorem uniqueStart {u v} (h : Start i a u) (g : Start i a v) : u=v := by
  cases h <;> cases g <;> rfl
def boundary (s : St) := s.p = .scan ∨ s.p = .stop
theorem off (s : St) (h : boundary s) : Decision.next s = none := by
  obtain ⟨p,y,r,l,q,x,o⟩ := s
  change p = .scan ∨ p = .stop at h
  rcases h with rfl|rfl <;> rfl
theorem unique (u : Turn i a b) (v : Turn i a c) (e : boundary b) (f : boundary c) : b=c := by
  obtain ⟨t,y,x,g,h,k⟩ := u
  obtain ⟨t',y',x',g',h',k'⟩ := v
  have E := uniqueStart g g'
  subst t'
  have A := Search.only h h' rfl rfl
  cases A
  exact Decision.only k k' (off _ e) (off _ f)

inductive Report : St → Bits → Prop where
  | halt {a b : St} : Turn false a b → b.p = .stop → Report a b.out
  | cont {a b : St} {w : Bits} : Turn false a b → b.p = .scan → Report b w → Report a w

def result (c : Tape.Cfg n) := LogProof.readTape (c.a :: c.right)
theorem classify {s : Tape.Cfg n} (r : Represents p (image p T trailer) s a)
    (v : Turn i a b) (h : boundary b) :
    (T i s.q s.a = none ∧ b.p = .stop ∧ b.out = result s) ∨
    (T i s.q s.a ≠ none ∧ b.p = .scan ∧
     Represents p (image p T trailer) (Tape.next (T i) s) b) := by
  by_cases d : T i s.q s.a = none
  · obtain ⟨z,x,l,rfl,rfl⟩ := r
    obtain ⟨t,u,e,g⟩ := stop p z T trailer x l i d
    have Z := unique v u h (.inr e)
    subst t
    exact .inl ⟨d,e,g⟩
  · obtain ⟨t,u,k⟩ := advance p T trailer i r d
    have e : t.p = .scan := by obtain ⟨_,_,_,_,rfl⟩ := k; rfl
    have Z := unique v u h (.inl e)
    subst t
    exact .inr ⟨d,e,k⟩

theorem sound {s : Tape.Cfg n} {w} (r : Represents p (image p T trailer) s a)
    (h : Report a w) : LogProof.Result (T false) s w := by
  induction h generalizing s with
  | halt u e =>
    rcases classify r u (.inr e) with ⟨d,_,k⟩|⟨_,g,_⟩
    · exact ⟨0,d,k.symm⟩
    · rw [e] at g; contradiction
  | cont u e _ ih =>
    rcases classify r u (.inl e) with ⟨_,g,_⟩|⟨_,_,k⟩
    · rw [e] at g; contradiction
    · obtain ⟨j,d⟩ := ih k
      exact ⟨j+1,d⟩

theorem still {s : Tape.Cfg n} (h : T false s.q s.a = none) (j : Nat) :
    Tape.trace (T false) s j = s := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Tape.trace,show Tape.next (T false) s = s by simp [Tape.next,h],ih]

theorem complete {s : Tape.Cfg n} {w} (r : Represents p (image p T trailer) s a)
    (h : LogProof.Result (T false) s w) : Report a w := by
  obtain ⟨j,g⟩ := h
  induction j generalizing s a with
  | zero =>
    obtain ⟨z,x,l,rfl,rfl⟩ := r
    obtain ⟨b,v,e,k⟩ := stop p z T trailer x l false g.1
    have eq := k.trans g.2
    exact eq ▸ Report.halt v e
  | succ j ih =>
    by_cases e : T false s.q s.a = none
    · dsimp only at g
      rw [still e] at g
      obtain ⟨z,x,l,rfl,rfl⟩ := r
      obtain ⟨b,v,d,k⟩ := stop p z T trailer x l false e
      have eq := k.trans g.2
      exact eq ▸ Report.halt v d
    · obtain ⟨b,v,k⟩ := advance p T trailer false r e
      have d : b.p = .scan := by obtain ⟨_,_,_,_,rfl⟩ := k; rfl
      exact .cont v d (ih k g)

def launch (p : Fin n) (T : Machine n) (trailer x : Bits) :=
  Decision.atRow .scan [] x [] [] (image p T trailer) []
theorem init (p : Fin n) (T : Machine n) (trailer x : Bits) :
    Represents p (image p T trailer) (Contract.input p x) (launch p T trailer x) :=
  ⟨p,x,[],rfl,(initial p x _).symm⟩

theorem graph (p : Fin n) (T : Machine n) (trailer x w : Bits) :
    LogProof.Result (T false) (Contract.input p x) w ↔ Report (launch p T trailer x) w :=
  ⟨complete (init p T trailer x),sound (init p T trailer x)⟩
theorem productive (p : Fin n) (T : Machine n) (trailer x : Bits)
    (h : ¬∃ w, LogProof.Result (T false) (Contract.input p x) w) (k : Nat) :
    ∃ b, Turns k (launch p T trailer x) b ∧ b.p = .scan := by
  have live : ∀ j, j<k → let t := Tape.trace (T false) (Contract.input p x) j; T false t.q t.a ≠ none := by
    intro j _ t e
    exact h ⟨result t,j,e,rfl⟩
  obtain ⟨b,t,_,_,_,_,rfl⟩ := prefixes p T trailer k (init p T trailer x) live
  exact ⟨_,t,rfl⟩

#print axioms Relay.Cycle.unique
#print axioms Relay.Cycle.classify
#print axioms Relay.Cycle.sound
#print axioms Relay.Cycle.complete
#print axioms Relay.Cycle.graph
#print axioms Relay.Cycle.productive
end Relay.Cycle
