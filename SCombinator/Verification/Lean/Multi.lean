import Channel
namespace Multi
open Head45 Head45.Term Return47
set_option maxHeartbeats 5000000
inductive Par : Term → Term → Prop where
| leaf : Par S S
| atm (i) : Par (atom i) (atom i)
| app {a b c d} : Par a c → Par b d → Par (a ⬝ b) (c ⬝ d)
| fire {a b c d e f} : Par a d → Par b e → Par c f → Par (S ⬝ a ⬝ b ⬝ c) (d ⬝ f ⬝ (e ⬝ f))
theorem same (x : Term) : Par x x := by
  induction x with
  | S => exact .leaf
  | atom i => exact .atm i
  | ap _ _ i j => exact .app i j
def dev : Term → Term
  | ap (ap (ap S a) b) c => dev a ⬝ dev c ⬝ (dev b ⬝ dev c)
  | ap a b => dev a ⬝ dev b
  | a => a
variable {x y z : Term}
theorem triangle (p : Par x y) : Par y (dev x) := by
  induction p with
  | leaf => exact .leaf
  | atm i => exact .atm i
  | fire _ _ _ i j k => exact .app (.app i k) (.app j k)
  | @app a b c d f g i j =>
    by_cases h : ∃ r s, a = S ⬝ r ⬝ s
    · rcases h with ⟨r,s,rfl⟩
      cases f with
      | app f1 f2 =>
        cases f1 with
        | app f0 f3 =>
          cases f0
          change Par _ (S ⬝ dev r ⬝ dev s) at i
          cases i with
          | app i1 i2 =>
            cases i1 with
            | app _ i3 => exact .fire i3 i2 j
    · have eq : dev (a ⬝ b) = dev a ⬝ dev b := by
        rw [dev]
        exact fun r s eq => h ⟨r,s,eq⟩
      rw [eq]
      exact .app i j
inductive Reach : Term → Term → Prop where
| refl (a) : Reach a a
| step {a b c} : Par a b → Reach b c → Reach a c
theorem strip (p : Par x y) (q : Reach x z) : ∃ w, Reach y w ∧ Par z w := by
  induction q generalizing y with
  | refl => exact ⟨_,.refl _,p⟩
  | step a _ ih =>
    obtain ⟨w,r,s⟩ := ih (triangle a)
    exact ⟨w,.step (triangle p) r,s⟩
theorem join (p : Reach x y) (q : Reach x z) : ∃ w, Reach y w ∧ Reach z w := by
  induction p generalizing z with
  | refl => exact ⟨_,q,.refl _⟩
  | step a _ ih =>
    obtain ⟨_,b,c⟩ := strip a q
    obtain ⟨_,d,e⟩ := ih b
    exact ⟨_,d,.step c e⟩
def hd : Term → Term
| ap a _ => hd a
| a => a
theorem stable {i} (p : Reach x y) (h : hd x = atom i) : hd y = atom i := by
  induction p with
  | refl => exact h
  | step a _ ih =>
    apply ih
    clear ih
    suffices ∀ {u v}, Par u v → hd u = atom i → hd v = atom i from this a h
    intro u v b
    induction b with
    | app _ _ j _ => exact j
    | fire => simp [hd]
    | _ => exact id
theorem hp (a : Term) (xs : List Term) : hd (plug a xs) = hd a := by
  induction xs generalizing a with
  | nil => rfl
  | cons b l ih => exact ih (a ⬝ b)
theorem pp (p : Par x y) (l : List Term) : Par (plug x l) (plug y l) := by
  induction l generalizing x y with
  | nil => exact p
  | cons a _ ih => exact ih (.app p (same a))
theorem liftHead (p : Steps x y) : Reach x y := by
  induction p with
  | refl => exact .refl _
  | step _ _ _ l _ ih => exact .step (pp (.fire (same _) (same _) (same _)) l) ih
theorem recover {n i a} (p : Pre n x (atom i) a) (l : List Term)
    (q : Reach (plug x l) y) : ∃ w, Reach y w ∧ hd w = atom i := by
  obtain ⟨_,r⟩ := p l
  have t := sound r
  rw [treeSp,treeSp] at t
  obtain ⟨w,u,v⟩ := join q (liftHead t)
  exact ⟨w,u,stable v (hp _ _)⟩
theorem exclusive {i j a b} (p : Reach (Channel.entry (atom i) a b) y)
    (h : hd y = atom j) : j = i := by
  obtain ⟨_,r,e⟩ := recover (Channel.direct (atom i) a b) [] p
  exact Term.atom.inj ((stable r h).symm.trans e)
def mul (a b : Fin 4) : Fin 4 :=
  if a = 0 then 0 else if a = 1 then b else if a = 2 then
    (if b = 0 then 1 else if b = 3 then 3 else 2) else 3
theorem mono : ∀ a b c d : Fin 4, a ≤ c → b ≤ d → mul a b ≤ mul c d := by decide
theorem law : ∀ a b c : Fin 4, mul (mul (mul 2 a) b) c ≥ mul (mul a c) (mul b c) := by decide
def val : Term → Fin 4
| S => 2
| atom i => if i < 2 then 0 else 3
| ap a b => mul (val a) (val b)
theorem inc (p : Par x y) : val y ≤ val x := by
  induction p with
  | app _ _ i j => exact mono _ _ _ _ i j
  | fire _ _ _ i j k => exact Nat.le_trans (mono _ _ _ _ (mono _ _ _ _ i k) (mono _ _ _ _ j k)) (law _ _ _)
  | _ => exact Nat.le_refl _
theorem pureVal (h : Closed x) : val x = 2 := by
  induction x with
  | S => rfl
  | atom => contradiction
  | ap _ _ i j => rw [val,i h.1,j h.2]; rfl
theorem bottom (h : val x = 0) (l : List Term) : val (plug x l) = 0 := by
  induction l generalizing x with
  | nil => exact h
  | cons a _ ih => exact ih (x := x ⬝ a) (by rw [val,h]; rfl)
theorem third (h : Closed x) (l : List Term)
    (p : Reach (plug (x ⬝ atom 0 ⬝ atom 1) l) y) (e : hd y = atom 2) : False := by
  have b : val (plug (x ⬝ atom 0 ⬝ atom 1) l) = 0 :=
    bottom (by simp only [val,pureVal h]; rfl) l
  have t : val y = 3 := by
    clear p
    induction y with
    | S => contradiction
    | atom i => cases Term.atom.inj e; rfl
    | ap _ _ i _ => rw [val,i e]; rfl
  have m : ∀ {u v}, Reach u v → val v ≤ val u := by
    intro u v r
    induction r with
    | refl => exact Nat.le_refl _
    | step a _ ih => exact Nat.le_trans ih (inc a)
  have r := m p
  rw [b,t] at r
  exact (by decide : ¬ (3 : Fin 4) ≤ 0) r
#print axioms Channel.commit
#print axioms exclusive
#print axioms third
theorem testAsk (x a b : Term) : Pre 3 (Channel.ask x ⬝ a ⬝ b) b (a ⬝ b) :=
  fun _ => ⟨_,rfl⟩
theorem noFactory (h : Closed x) (p : Reach (x ⬝ atom 0) (Channel.ask y)) : False := by
  have lift : ∀ {u v}, Reach u v → Reach (u ⬝ atom 1 ⬝ atom 2) (v ⬝ atom 1 ⬝ atom 2) := by
    intro u v r
    induction r with
    | refl => exact .refl _
    | step a _ ih => exact .step (.app (.app a (same _)) (same _)) ih
  obtain ⟨_,r⟩ := testAsk y (atom 1) (atom 2) []
  have k := sound r
  rw [treeSp,treeSp] at k
  have trans : ∀ {u v w}, Reach u v → Reach v w → Reach u w := by
    intro u v w a b
    induction a with
    | refl => exact b
    | step f _ ih => exact .step f (ih b)
  exact third h [atom 2] (trans (lift p) (liftHead k)) (hp _ _)
theorem shortcut : ∃ a b, Closed a ∧ Closed b ∧ Reach a b ∧ ¬ Steps a b := by
  refine ⟨S ⬝ (S ⬝ S ⬝ S ⬝ S), S ⬝ (S ⬝ S ⬝ (S ⬝ S)),by simp [Closed],
    by simp [Closed],.step (.app .leaf (.fire .leaf .leaf .leaf)) (.refl _),?_⟩
  have len : ∀ (u : Term) (xs : List Term), (spine (plug u xs) []).2.length ≥ xs.length := by
    intro u xs
    suffices ∀ (l : List Term), spine (plug u xs) l = spine u (xs ++ l) by
      rw [this,List.append_nil]
      clear this; induction u generalizing xs with
      | ap _ b ih _ => exact Nat.le_trans (Nat.le_succ _) (ih (b::xs))
      | _ => exact Nat.le_refl _
    intro l
    induction xs generalizing u with
    | nil => rfl
    | cons b xs ih => exact ih (u ⬝ b)
  have gen : ∀ {a b}, Steps a b → a = b ∨ (spine a []).2.length ≥ 3 := by
    intro a b r
    cases r with
    | refl => exact .inl rfl
    | step f g v l _ => exact .inr (Nat.le_trans (by simp) (len S (f::g::v::l)))
  intro r
  rcases gen r with e | e
  · cases e
  · exact (by decide : ¬ 1 ≥ (3 : Nat)) e
#print axioms noFactory
#print axioms shortcut
end Multi
