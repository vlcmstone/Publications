import F50Slots

/- A physical cube above any reduct, from the actual pair preparation.
   This theorem is independent of the union law for arbitrary batches. -/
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
open Fixed50.Cube (Layout Mask idle Cost Incl gap publish)
open Fixed50.View (W V target)
variable {q : Fin n} {J : List Word} {d₀ : List Nat} {f : Mask → Tree}

def picked (J : List Word) (m : Mask) (s : Word) : Bool :=
  match index J s with
    | none => false
    | some j => m j

def Answers (p : Fin n) (M : ROM.Machine n) (z : Word) (x : Tree)
    (J : List Word) (f : Mask → Tree) :=
  ∀ m, Patch (f m) (f m) ∧ W n (f m)=V n (f m) ∧
    ∀ s, V n (f m) s = if picked J m s then target p M z s else W n x s

theorem readAt (h : Path (atInput q M z) x) :
    V n x=direct (ROM.zero q) (Contract.input (ROM.zero q) z) x :=
  funext (View.knows h)

theorem localCube (h : Path (atInput q M z) x)
    (nodup : J.Nodup) (on : ∀ s ∈ J, Eligible (W n x) s) :
    ∃ d f, (names d).Perm (List.range J.length) ∧ (∀ t, key d t=index J t) ∧
      Layout (names d) x f ∧ ∀ m, Patch (f m) (f m) ∧
        Effect d m (W n x) (V n (f m)) := by
  obtain ⟨y,k,r,e,_⟩ := Sites.canonical (Screen.localLaw q M z) h
  have b := h.trans r
  let a := ROM.zero q
  let N := Numbering.normalized q M
  have v : W n x=direct a (Contract.input a z) y := e.trans (readAt b)
  rw [v] at on
  obtain ⟨d,rq,perm,keys⟩ := compile nodup (fun s g => admissible (on s g))
  have p : Path (atInput a N z) y := by rw [View.normalized] at b;exact b
  obtain ⟨f,l,u⟩ := (prepare d a N).1 ((root a N z).down p)
    (fixedStart a N z p k.settled) rq
  refine ⟨d,f,perm,keys,.wait r l,?_⟩
  intro m
  rw [v,readAt (b.trans (l.access m))]
  exact u m

theorem prepare_frontier (h : Path (atInput q M z) x)
    (nodup : J.Nodup) (on : ∀ s ∈ J, Eligible (W n x) s) :
    ∃ (d : List Nat) (f : Mask → Tree), d.Perm (List.range J.length) ∧ Layout d x f ∧ Answers q M z x J f := by
  obtain ⟨d,f,perm,keys,l,b⟩ := localCube h nodup on
  refine ⟨names d,f,perm,l,?_⟩
  intro m
  have r := h.trans (l.access m)
  obtain ⟨a,t⟩ := b m
  refine ⟨a,View.equal r a,?_⟩
  intro s
  specialize t s
  rw [keys] at t
  unfold picked
  cases u : index J s with
  | none => rw [u] at t; exact t
  | some i =>
    rw [u] at t
    have d : W n x s=none ∧ (V n (f m) s).isSome=m i := t
    cases v : V n (f m) s with
    | none =>
      have k := d.2
      rw [v] at k
      simp [← k,d.1]
    | some y =>
      have k := d.2
      rw [v] at k
      have j := (Journal.direct (Screen.renamed q M z) r (.nil _) v).1
      simp [← k,j]

theorem silent (g : Answers p M z x J f) : W n (f idle)=W n x ∧ V n (f idle)=W n x := by
  obtain ⟨_,u,e⟩ := g idle
  have t : V n (f idle)=W n x := by
    funext s
    rw [e,picked]
    cases index J s <;> rfl
  exact ⟨u.trans t,t⟩

theorem between (h : Path (atInput p M z) x) (g : Answers p M z x J f)
    (a : Path x y) (b : Path y (f idle)) : W n y=W n x := by
  have law := Screen.renamed p M z
  funext s
  cases u : W n x s with
  | some v => exact (Journal.promoted law h a u).2
  | none =>
    cases t : W n y s with
    | none => rfl
    | some v =>
      have d := (Journal.promoted law (h.trans a) b t).2
      rw [(silent g).1,u] at d
      contradiction

theorem hypercube (h : Path (atInput q M z) x)
    (nodup : J.Nodup) (on : ∀ s ∈ J, Eligible (W n x) s) :
    ∃ (d : List Nat) (f : Mask → Tree) (vs : List Tree),
      d.Perm (List.range J.length) ∧ Layout d x f ∧ Answers q M z x J f ∧
      vs.length=2^J.length ∧ vs.Nodup ∧ (∀ y, y ∈ vs ↔ ∃ m, f m=y) ∧
      (∀ y ∈ vs, Path x y) ∧
      (∀ y, Path x y → Path y (f idle) → W n y=W n x) ∧
      (∀ a b, Path (f a) (f b) ↔ Incl d a b) ∧
      (∀ a b, Incl d a b → Cost (gap d a b) (f a) (f b) ∧
        ∀ k, Cost k (f a) (f b) → gap d a b ≤ k) ∧
      (∀ (a : Mask) (t : List Nat), t.Nodup → (∀ i ∈ t, i ∈ d ∧ a i=false) →
        Cost t.length (f a) (f (publish t a))) := by
  obtain ⟨d,f,r,l,e⟩ := prepare_frontier h nodup on
  have no := r.symm.nodup List.nodup_range
  obtain ⟨vs,nv,k,a,b⟩ := Cube.vertices l no
  rw [r.length_eq,List.length_range] at nv
  exact ⟨d,f,vs,r,l,e,nv,k,a,b,fun _ => between h e,fun _ _ => l.order,
    fun _ _ i => Cube.cube_distance l i,fun _ t j u => Cube.permute l no t j u⟩

#print axioms Fixed50.FrontierProof.readAt
#print axioms Fixed50.FrontierProof.localCube
#print axioms Fixed50.FrontierProof.prepare_frontier
#print axioms Fixed50.FrontierProof.silent
#print axioms Fixed50.FrontierProof.between
#print axioms Fixed50.FrontierProof.hypercube
end Fixed50.FrontierProof
