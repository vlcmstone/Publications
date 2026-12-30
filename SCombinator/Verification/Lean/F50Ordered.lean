import F50Hypercube
import RelayLarger

/- One requested publication uses a cube with one coordinate. The silent
   part can be empty, and we never infer atomicity for other paths. -/
namespace Fixed50.FrontierProof
open Bare Bare.Tree Relay Physical Free
open Relay.Fresh (Cut Level atLevel Develop Rim Door)
open Relay.Look (arms scan spot Label walk terminal)
open Relay.Service (duo)
open Relay.Early (Clear Later Mount Promise Patch Seek)
open Relay.Fibre (Live)
open Contract (chain)
open Fixed50.Screen (Next Point focus)
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
variable {n : Nat} {p : Fin n} {M : ROM.Machine n}
  {c c' : Tape.Cfg n} {z : Word} {ids : List Nat} {x y a b u t : Tree} {i j : Bool}
  {d : Level} {l r : List Tree} {s : Word}
open Relay.Focus (insert Schedule)
open Fixed50.Cube (idle write)
open Fixed50.View (W V target)
open LeftmostH (Step)
variable {q : Fin n} {J : List Word} {U : MapAt n}

def Pause (n : Nat) (x y : Tree) :=
  Path x y ∧ (∀ t, Path x t → Path t y → W n t=W n x) ∧ V n y=W n x

inductive Ordered (n : Nat) : Tree → List Word → Tree → Prop where
  | stop {x z : Tree} : Pause n x z → Ordered n x [] z
  | next {x a b z : Tree} {s : Word} {l : List Word} {e : Label n} :
      Pause n x a → Step a b → W n a s=none →
      W n b=insert (W n a) s e → V n b=W n b →
      Ordered n b l z → Ordered n x (s::l) z

theorem Ordered.path (h : Ordered n x J y) : Path x y := by
  induction h with
  | stop a => exact a.1
  | next a b _ _ _ _ ih => exact a.1.trans (.more b ih)

theorem resting (h : Path (atInput p M z) x) : ∃ t, Pause n x t := by
  obtain ⟨_,f,k⟩ := prepare_frontier (J:=[]) h (by simp) (by simp)
  exact ⟨_,k.2.1.access idle,fun _ => between h k.2.2,(silent k.2.2).2⟩

theorem real (h : Path (atInput p M z) x) (q : W n x s=some (c,none)) (i : Bool) :
    target p M z (s++[i])=some (Report.action (Numbering.normalized p M) i c) := by
  have a := (Journal.promoted (Screen.renamed p M z) h (.nil _) q).1
  rw [target,← Numbering.atRoot] at a ⊢
  exact Report.child a i

theorem singleton (h : Path (atInput p M z) x) (q : W n x s=some (c,none))
    (off : W n x (s++[i])=none) :
    ∃ a b, Pause n x a ∧ Step a b ∧ W n a (s++[i])=none ∧
      W n b=insert (W n x) (s++[i]) (Report.action (Numbering.normalized p M) i c) ∧
      V n b=W n b := by
  have ok : ∀ t ∈ [s++[i]], Eligible (W n x) t := by
    intro t j
    rw [List.mem_singleton.mp j]
    exact ⟨s,i,c,rfl,q,off⟩
  obtain ⟨d,f,j,l,r⟩ := prepare_frontier h (by simp) ok
  have a := silent r
  let m := Cube.write 0 true idle
  have b : Step (f idle) (f m) :=
    Cube.edge l (j.symm.nodup List.nodup_range) (j.mem_iff.mpr (by simp)) rfl
  refine ⟨_,_,⟨l.access idle,fun _ => between h r,a.2⟩,b,by rw [a.1,off],?_,(r m).2.1.symm⟩
  funext t
  rw [(r m).2.1,(r m).2.2 t]
  by_cases u : t=s++[i]
  · subst t
    simp [Relay.Focus.insert,picked,index,m,Cube.write,real h q i]
  · simp [Relay.Focus.insert,picked,index,u]

theorem ordered (h : Path (atInput p M z) x)
    (q : Schedule (Numbering.normalized p M) (W n x) J U) :
    ∃ y, Ordered n x J y ∧ W n y=U ∧ V n y=U := by
  generalize e : W n x=T at q
  induction q generalizing x with
  | endAt =>
    obtain ⟨a,u⟩ := resting h
    exact ⟨_,.stop u,(u.2.1 a u.1 (.nil _)).trans e,u.2.2.trans e⟩
  | add d f _ ih =>
    rw [← e] at d f
    obtain ⟨a,b,g,k,j,w,t⟩ := singleton h d f
    have r := g.2.1 a g.1 (.nil _)
    have a' := w
    rw [← r] at a'
    rw [e] at w
    obtain ⟨_,u,y,z⟩ := ih (h.trans (g.1.trans (.more k (.nil _)))) w
    exact ⟨_,.next g k j a' t u,y,z⟩

#print axioms Fixed50.FrontierProof.Ordered.path
#print axioms Fixed50.FrontierProof.resting
#print axioms Fixed50.FrontierProof.real
#print axioms Fixed50.FrontierProof.singleton
#print axioms Fixed50.FrontierProof.ordered
end Fixed50.FrontierProof
