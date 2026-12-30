import F50ProjectPath

/- A path may be arbitrarily long even with an empty list of changes.
   The number of changes, on the other hand, depends only on the two
   end views. -/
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

theorem divide (h : Path (atInput p M z) x) (q : Path x y) (r : Path y t) :
    New n x t s ↔ New n x y s ∨ New n y t s := by
  constructor
  · intro j
    by_cases b : Published n y s
    · exact .inl ⟨b,j.2⟩
    · exact .inr ⟨j.1,b⟩
  · rintro (a|a)
    · exact ⟨remains (h.trans q) r a.1,a.2⟩
    · exact ⟨a.1,fun v => a.2 (remains h q v)⟩

theorem Log.changes (h : Path (atInput p M z) x) (j : Log n x l t J) :
    J.Nodup ∧ ∀ s, s ∈ J ↔ New n x t s := by
  induction j with
  | nil => exact ⟨List.nodup_nil,fun _ => iff_of_false (List.not_mem_nil) (fun u => u.2 u.1)⟩
  | @silent x y t l J q e g ih =>
    have u : Path x y := .more q (.nil _)
    obtain ⟨d,k⟩ := ih (h.trans u)
    refine ⟨d,fun s => ?_⟩
    rw [k s,divide h u g.path]
    exact ⟨Or.inr,fun a => a.elim (fun v => (differs v e).elim) id⟩
  | @add x y t l s J q a g ih =>
    have u : Path x y := .more q (.nil _)
    obtain ⟨d,k⟩ := ih (h.trans u)
    refine ⟨List.nodup_cons.mpr ⟨fun f => ((k s).mp f).2 a.1,d⟩,fun r => ?_⟩
    rw [List.mem_cons,k r,divide h u g.path]
    have eq : r=s ↔ New n x y r :=
      ⟨fun b => b.symm ▸ a,fun b => atomic_W h q b a⟩
    rw [eq]

theorem permutation (h : Path (atInput p M z) x) (r : Log n x l a J)
    (t : Log n x k b K) (e : W n a=W n b) : J.Perm K := by
  obtain ⟨u,j⟩ := Log.changes h r
  obtain ⟨v,q⟩ := Log.changes h t
  apply (List.perm_ext_iff_of_nodup u v).mpr
  intro s
  rw [j,q]
  unfold New Published
  rw [e]

theorem costLog (h : Path (atInput p M z) x) {i : Nat} (q : Cube.Cost i x y) :
    ∃ l J, Log n x l y J ∧ l.length=i := by
  suffices v : ∃ l, Walk x l y ∧ l.length=i by
    obtain ⟨l,w,f⟩ := v
    obtain ⟨J,g,_⟩ := project h w
    exact ⟨l,J,g,f⟩
  clear h
  induction q with
  | nil => exact ⟨[],.nil _,rfl⟩
  | go a _ ih =>
    obtain ⟨l,w,e⟩ := ih
    exact ⟨_::l,.more a w,congrArg Nat.succ e⟩

theorem lower (h : Path (atInput p M z) x) (r : Log n x l a J) {i : Nat}
    (c : Cube.Cost i x b) (e : W n a=W n b) : J.length≤i := by
  obtain ⟨k,K,t,g⟩ := costLog h c
  rw [(permutation h r t e).length_eq,←g]
  exact t.bound

#print axioms Fixed50.Projection.divide
#print axioms Fixed50.Projection.Log.changes
#print axioms Fixed50.Projection.permutation
#print axioms Fixed50.Projection.costLog
#print axioms Fixed50.Projection.lower
end Fixed50.Projection
