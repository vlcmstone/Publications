import Std
/- Appendix E.  The observer is independent of the program.  Projection
   from actual runs to these data remains a separate proof obligation.
   Literal table from Extensions/Progressive/Frontier.lean, SHA-256
   10480439384912c080f4036641c9dd1505a312b86887c79148b68aba9f6b979f. -/
namespace ArticlePulse
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

inductive Event where
  | quiet
  | bit (b : Bool)
  | finish
  deriving DecidableEq

def data (c h i j z : Bool) : Event :=
  if h=c ∧ i=c ∧ j=c then .bit (c ^^ z) else .quiet

def long (n : Nat) : Prop := n % 131072 = 118374 ∨ n % 131072 = 12697
instance (n : Nat) : Decidable (long n) := by unfold long; infer_instance

/-- n is a binary numeral for the most recent bits, newest on the right.
    b is addressed from zero on that same end. -/
def read (size n : Nat) (b : Nat → Bool) : Event :=
  if size < 53738 then .quiet
  else if n % 2048 = 239 then .finish
  else if long n then data (b 0) (b 1698) (b 49537) (b 51395) (b 53737)
  else .quiet

theorem separate (n : Nat) (h : long n) : n % 2048 ≠ 239 := by
  unfold long at h
  omega

theorem ends (s n : Nat) (b : Nat → Bool) :
    read s n b = .finish ↔ 53738 ≤ s ∧ n % 2048 = 239 := by
  by_cases a : s < 53738
  · simp [read,a,Nat.not_le.mpr a]
  by_cases e : n % 2048 = 239
  · simp [read,a,e,Nat.le_of_not_lt a]
  by_cases h : long n
  · simp [read,a,e,h,data]
    split <;> simp
  · simp [read,a,e,h]

theorem report (s n : Nat) (b : Nat → Bool) (x : Bool) :
    read s n b = .bit x ↔ 53738 ≤ s ∧ long n ∧ b 1698 = b 0 ∧
        b 49537 = b 0 ∧ b 51395 = b 0 ∧ (b 0 ^^ b 53737) = x := by
  by_cases a : s < 53738
  · simp [read,a,Nat.not_le.mpr a]
  by_cases h : long n
  · simp [read,a,h,separate n h,Nat.le_of_not_lt a,data]
    by_cases g : b 1698=b 0 ∧ b 49537=b 0 ∧ b 51395=b 0
    · simp [g.1,g.2.1,g.2.2]
    · rw [ite_eq_right g]
      simp only [reduceCtorEq, false_iff]
      intro t
      exact g ⟨t.1,t.2.1,t.2.2.1⟩
  · by_cases e : n % 2048 = 239 <;> simp [read,a,h,e]

def sent (t : Nat) : Event :=
  if t=33 then .bit false else if t=63 then .bit true else .quiet

abbrev Summary := Nat × Nat × Nat × List Nat
def expected : List Summary := [
  (64,0,0,[89857,0,0,0,0,1,1]),
  (66,0,0,[105478,0,0,0,1,0,1]),
  (67,0,0,[107566,0,0,0,0,0,0]),
  (51,0,0,[98775,0,0,0,0,0,0]),
  (52,0,0,[100863,1,0,0,1,0,0]),
  (11,0,0,[106476,0,0,0,1,0,1]),
  (12,0,0,[72333,0,0,1,0,0,1]),
  (13,0,0,[85467,0,0,0,0,0,0]),
  (14,0,0,[89338,0,0,1,0,0,0]),
  (15,0,0,[79003,0,0,0,0,1,0]),
  (20,0,0,[90364,1,1,1,0,0,1]),
  (21,0,0,[107753,0,0,0,1,0,1]),
  (28,0,0,[91189,1,1,1,0,0,1]),
  (29,0,0,[93277,1,1,0,1,0,0]),
  (10,0,0,[74637,0,0,1,0,0,1]),
  (17,0,0,[71187,1,0,0,0,0,0]),
  (18,0,0,[71133,1,0,0,0,0,0]),
  (6,0,0,[77459,0,0,0,0,0,0]),
  (7,0,0,[79547,0,0,0,0,0,0]),
  (8,0,0,[102160,0,0,1,0,0,0]),
  (8,1,0,[104248,0,0,1,1,1,0]),
  (30,0,0,[81727,1,0,1,0,0,0]),
  (31,0,0,[79392,1,0,0,1,0,1]),
  (32,0,0,[85363,1,1,0,1,0,0]),
  (62,0,0,[84734,1,1,0,1,0,0]),
  (33,0,0,[84353,1,1,1,1,1,1]),
  (63,0,0,[83724,1,1,1,1,1,0]),
  (35,0,0,[84836,1,1,1,0,1,1]),
  (36,0,0,[86652,1,1,0,1,0,0]),
  (37,0,0,[101707,1,1,0,0,1,1]),
  (38,0,0,[106785,0,0,0,1,1,0]),
  (39,0,0,[103795,1,1,0,0,1,1]),
  (40,0,0,[108873,0,0,0,0,1,1]),
  (43,0,0,[98345,1,0,0,0,0,0]),
  (44,0,0,[100433,1,0,0,0,1,0]),
  (42,0,0,[97335,1,0,0,1,1,0]),
  (45,0,0,[87782,0,0,1,0,1,1]),
  (46,0,0,[106168,0,0,0,0,0,0]),
  (47,0,0,[104697,0,0,0,1,1,0]),
  (48,0,0,[108873,0,0,0,1,1,1]),
  (50,0,0,[74769,0,0,1,0,0,0]),
  (53,0,0,[60039,0,0,1,0,1,0]),
  (54,0,0,[68425,0,0,0,0,0,0]),
  (55,0,0,[63306,1,0,0,1,1,1]),
  (57,0,0,[56534,1,0,0,1,1,1]),
  (58,0,0,[68496,1,0,0,0,0,1]),
  (60,0,0,[68496,1,0,0,0,0,1]),
  (64,0,1,[89857,0,1,1,1,0,1]),
  (66,0,1,[105478,1,1,1,0,1,0]),
  (67,0,1,[107566,1,1,1,1,1,1]),
  (51,0,1,[98775,1,1,1,1,1,1]),
  (52,0,1,[100863,0,1,1,0,1,0]),
  (11,0,1,[106476,0,0,1,0,1,0]),
  (12,0,1,[72333,1,0,0,1,0,0]),
  (13,0,1,[85467,1,1,1,1,1,1]),
  (14,0,1,[89338,1,1,0,1,0,0]),
  (15,0,1,[79003,1,1,1,0,0,1]),
  (20,0,1,[90364,0,0,0,1,1,0]),
  (21,0,1,[107753,1,0,1,0,1,1]),
  (28,0,1,[91189,0,0,0,1,1,0]),
  (29,0,1,[93277,0,0,1,0,0,1]),
  (10,0,1,[74637,1,0,0,1,1,0]),
  (17,0,1,[71187,1,1,1,1,1,1]),
  (18,0,1,[71133,1,1,1,1,1,1]),
  (6,0,1,[77459,1,1,1,1,1,1]),
  (7,0,1,[79547,1,1,1,1,1,1]),
  (8,0,1,[102160,1,1,0,1,1,1]),
  (8,1,1,[104248,1,1,1,0,0,1]),
  (30,0,1,[81727,0,1,1,0,0,1]),
  (31,0,1,[79392,0,1,1,0,1,0]),
  (32,0,1,[85363,0,0,1,1,1,1]),
  (62,0,1,[84734,0,0,1,1,1,1]),
  (33,0,1,[84353,0,0,0,0,0,0]),
  (63,0,1,[83724,0,0,0,0,0,1]),
  (35,0,1,[84836,0,0,0,1,0,0]),
  (36,0,1,[86652,0,0,1,0,0,1]),
  (37,0,1,[101707,0,0,0,1,0,0]),
  (38,0,1,[106785,1,0,0,0,0,1]),
  (39,0,1,[103795,0,0,1,0,0,0]),
  (40,0,1,[108873,1,0,1,0,0,0]),
  (43,0,1,[98345,1,1,0,0,0,1]),
  (44,0,1,[100433,1,1,1,0,0,1]),
  (42,0,1,[97335,1,1,1,0,0,1]),
  (45,0,1,[87782,1,0,0,1,0,0]),
  (46,0,1,[106168,1,1,1,1,1,1]),
  (47,0,1,[104697,1,0,0,0,0,1]),
  (48,0,1,[108873,1,0,1,0,0,0]),
  (50,0,1,[74769,1,1,0,1,1,1]),
  (53,0,1,[60039,1,1,1,1,0,0]),
  (54,0,1,[68425,1,1,1,1,1,0]),
  (55,0,1,[63306,1,1,1,0,0,0]),
  (57,0,1,[56534,1,1,1,1,1,1]),
  (58,0,1,[68496,1,1,1,0,1,1]),
  (60,0,1,[68496,1,1,1,0,1,1])]

def check : Summary → Bool
  | (t,_,e,[n,h,_,i,j,_,z]) =>
    decide (56534 ≤ n ∧ e ≤ 1 ∧ data (e==0) (h==1) (i==1) (j==1) (z==1) = sent t)
  | _ => false

theorem table : expected.length = 94 ∧ expected.all check = true := by decide +kernel

/-- At every classified long decision, the end rule is excluded and
    the bit rule selects precisely the two transmitting alternatives. -/
theorem classified {t edge e n h u i j v z s w : Nat} {b : Nat → Bool}
    (mem : (t,edge,e,[n,h,u,i,j,v,z]) ∈ expected)
    (len : n + 43 ≤ s) (sig : long w) (c : b 0 = (e==0))
    (p : b 1698 = (h==1)) (q : b 49537 = (i==1))
    (r : b 51395 = (j==1)) (a : b 53737 = (z==1)) :
    read s w b = sent t := by
  have g := List.all_eq_true.mp table.2 _ mem
  simp only [check,decide_eq_true_eq] at g
  have k : ¬ s < 53738 := by omega
  simp only [read,k,ite_false,separate w sig,sig,ite_true,c,p,q,r,a]
  exact g.2.2

/-- Pointwise lower bound for any fixed-window deterministic rule
    required to emit at the given dates. The two physical witnesses are
    inputs to this implication. -/
theorem sharp {m : Nat} (f : (Fin m → Bool) → Event)
    (a b : Nat → Bool) (agree : ∀ i, i < 53737 → a i = b i)
    (ha : f (fun i => a i.val) = .bit false)
    (hb : f (fun i => b i.val) = .bit true) : 53738 ≤ m := by
  apply Nat.le_of_not_lt
  intro h
  have eq : (fun i : Fin m => a i.val) = (fun i => b i.val) :=
    funext fun i => agree _ (by omega)
  rw [eq,hb] at ha
  contradiction
end ArticlePulse
#print axioms ArticlePulse.separate
#print axioms ArticlePulse.ends
#print axioms ArticlePulse.report
#print axioms ArticlePulse.table
#print axioms ArticlePulse.classified
#print axioms ArticlePulse.sharp
