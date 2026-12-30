import F50Exact
import F50Capacity

/- This corollary deliberately joins A2 and A3. Neither proof imports it.
   The address [] is visible before a physical step is taken. -/
namespace Fixed50.Projection
open Bare Relay Free Physical
open LeftmostH (Step)
open Relay.Focus (insert Schedule)
open Relay.Look (Label)
open Fixed50.View (W V target)
open Fixed50.PhysicalUnion (Published New atomic_W)
open Fixed50.FrontierProof (MapAt Ordered Pause)
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
variable {n : Nat} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {i : Bool} {z s r : Word} {e : Label n}
  {x y t a b : Tree} {l k : List Tree} {J K : List Word} {U : MapAt n}

theorem remains (h : Path (atInput p M z) x) (q : Path x y) (d : Published n x s) :
    Published n y s := by
  obtain ⟨a,u⟩ := d
  exact ⟨a,(Journal.promoted (Screen.renamed p M z) h q u).2⟩

theorem off (g : ¬Published n x s) : W n x s=none := by
  cases v : W n x s with
  | none => rfl
  | some a => exact (g ⟨a,v⟩).elim

theorem equalAt (h : Path (atInput p M z) x) (q : Path x y) (g : ¬New n x y s) :
    W n y s=W n x s := by
  by_cases a : Published n x s
  · obtain ⟨e,j⟩ := a
    exact (Journal.promoted (Screen.renamed p M z) h q j).2.trans j.symm
  · exact (off (fun v => g ⟨v,a⟩)).trans (off a).symm

theorem changed (h : Path (atInput p M z) x) (q : Path x y) (g : W n y≠W n x) :
    ∃ a, New n x y a := by
  by_contra b
  exact g (funext fun s => equalAt h q (fun a => b ⟨s,a⟩))

theorem split (s : Word) : s=[] ∨ ∃ r i, s=r++[i] := by
  induction s with
  | nil => exact .inl rfl
  | cons b s ih =>
    rcases ih with rfl|⟨r,i,rfl⟩
    · exact .inr ⟨[],b,rfl⟩
    · exact .inr ⟨b::r,i,rfl⟩

theorem parent {c₀ : Tape.Cfg n}
    (h : Forest.source M (s++[i]) c₀=some e) :
    ∃ d, Forest.source M s c₀=some (d,none) := by
  induction s generalizing c₀ with
  | nil => exact ⟨c₀,rfl⟩
  | cons j s ih =>
    rw [List.cons_append,Forest.source.eq_def] at h
    rw [Forest.source.eq_def]
    dsimp only at h ⊢
    cases k : M j c₀.q c₀.a with
    | none =>
      rw [k] at h
      cases s <;> contradiction
    | some a =>
      obtain ⟨d,w,m⟩ := a
      rw [k] at h
      exact ih h

theorem rootKnown (h : Path (atInput p M z) x) : Published n x [] := by
  exact Option.isSome_iff_exists.mp (FrontierProof.finite h).1

theorem enabledParent (h : Path (atInput p M z) x) (q : Step x y)
    (a : New n x y (s++[i])) : ∃ c, W n x s=some (c,none) := by
  have g : Path x y := .more q (.nil _)
  have f := h.trans g
  have b : Published n x s := by
    have t : Published n y s := PhysicalUnion.prefixPresent f a.1
    by_contra o
    have u := atomic_W h q a ⟨t,o⟩
    have l := congrArg List.length u
    simp at l
  obtain ⟨d,k⟩ := b
  obtain ⟨e,j⟩ := a.1
  have v := Screen.renamed p M z
  have t := (Journal.promoted v h (.nil _) k).1
  have u := (Journal.promoted v f (.nil _) j).1
  rw [target,← Numbering.atRoot] at t u
  obtain ⟨c,r⟩ := parent u
  exact ⟨c,k.trans (t.symm.trans r)⟩

theorem single (h : Path (atInput p M z) x) (q : Step x y) (a : New n x y r) :
    ∃ s i c, r=s++[i] ∧ W n x s=some (c,none) ∧ W n x r=none ∧
      W n y=insert (W n x) r (Report.action (Numbering.normalized p M) i c) := by
  rcases split r with rfl|⟨s,i,rfl⟩
  · exact (a.2 (rootKnown h)).elim
  obtain ⟨c,d⟩ := enabledParent h q a
  refine ⟨s,i,c,rfl,d,off a.2,?_⟩
  have g : Path x y := .more q (.nil _)
  funext u
  by_cases b : u=s++[i]
  · subst u
    obtain ⟨e,k⟩ := a.1
    have t := (Journal.promoted (Screen.renamed p M z) (h.trans g) (.nil _) k).1
    rw [Relay.Focus.insert,ite_eq_left rfl]
    exact k.trans (t.symm.trans (FrontierProof.real h d i))
  · rw [Relay.Focus.insert,ite_eq_right b]
    exact equalAt h g (fun w => b (atomic_W h q w a))

#print axioms Fixed50.Projection.remains
#print axioms Fixed50.Projection.off
#print axioms Fixed50.Projection.equalAt
#print axioms Fixed50.Projection.changed
#print axioms Fixed50.Projection.split
#print axioms Fixed50.Projection.parent
#print axioms Fixed50.Projection.rootKnown
#print axioms Fixed50.Projection.enabledParent
#print axioms Fixed50.Projection.single
end Fixed50.Projection
