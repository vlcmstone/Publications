import Once
namespace Inner
open Bare Bare.Tree LeftmostH Free OutputGuard
variable {a b c d : Tree}
/-- One maximal parallel innermost step, with none for normal forms. -/
def pi : Tree → Option Tree
 | S => none
 | app x y =>
   match pi x, pi y with
   | none,none => root (app x y)
   | some u,none => some (app u y)
   | none,some v => some (app x v)
   | some u,some v => some (app u v)
def round (x : Tree) := (pi x).getD x
theorem realize (x : Tree) : Path x (round x) := by
 induction x with
 | S => exact .nil _
 | app x y ih jh =>
   unfold round at *
   rw [pi]
   cases h : pi x <;> cases g : pi y <;> rw [h] at ih <;> rw [g] at jh
   · cases k : root (app x y) with
     | none => exact .nil _
     | some z => exact .more (rootStep k) (.nil _)
   all_goals exact ih.pair jh
theorem low (h : Path a b) (v : ar a < 2) : ar b < 2 := by
 induction h with
 | nil => exact v
 | more e _ ih => apply ih; rwa [deficient e (by omega)]
theorem kill (h : Lock.safe a) : good (round a) := by
 induction a with
 | S => trivial
 | app x y ih jh =>
   rcases h with ⟨f,g,m,_⟩
   by_cases e : x=F ∧ y=S
   · rcases e with ⟨rfl,rfl⟩
     change good (app T T)
     simp [good,T,ar]
   have w : good (app (round x) (round y)) := by
     refine ⟨ih f,jh g,fun h => ?_⟩
     have k := reflex (realize _) h
     exact low (realize x) ((m k).resolve_right (fun v => e ⟨v,k⟩))
   unfold round at *
   rw [pi]
   cases u : pi x <;> cases v : pi y <;> rw [u,v] at w
   · cases z : root (app x y) with
     | none => exact w
     | some t => exact closedGood (rootStep z) w
   all_goals exact w
theorem barrier (h : Lock.safe a) (p : Path (round a) b) : D b ≠ .yes :=
 Free.forever (kill h) p
theorem vault {n} (M : Tape.TM n) (q : Fin n) (x : List Bool) :
 let u := VaultSquare.seed M q x
 D u ≠ .yes ∧ ∀ t, Path (round u) t → D t ≠ .yes := by
 unfold VaultSquare.seed Matrix.protectedSeed Vault.packedSeed
 intro u
 constructor
 · intro h
   change Bare.Q.dead = Bare.Q.yes at h
   contradiction
 · exact fun _ => barrier (Vault.fit (Vault.well _ _) (Vault.bootOK _ _ _)).1
theorem preserve (h : Lock.safe a) (p : Path a b) : Lock.safe b := by
 induction p with
 | nil => exact h
 | more e _ ih => exact ih (Lock.closed e h)
theorem late {n} (M : Tape.TM n) (q : Fin n) (x : List Bool)
 (p : Path (VaultSquare.seed M q x) a) (g : Path (round a) b) :
 D b ≠ .yes ∧ ¬ LogProof.Dup b := by
 have f : Lock.safe (VaultSquare.seed M q x) := by
   unfold VaultSquare.seed Matrix.protectedSeed Vault.packedSeed
   exact (Vault.fit (Vault.well _ _) (Vault.bootOK _ _ _)).1
 have d := barrier (preserve f p) g
 exact ⟨d,fun v => d ((BareEvent.signal M q x b (p.trans ((realize a).trans g))).mp v)⟩
#print axioms late
#print axioms vault
end Inner
