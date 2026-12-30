import F50Instant

/- One family of trees for all finite extensions above this reduct.
   The map only reflects the order on subsets of the real addresses. -/
namespace Fixed50.SectionProof
open Bare Bare.Tree Relay Physical Free
open Relay.Fresh (side atSide)
open Relay.Look (arms scan spot Label walk terminal)
open Relay.Service (duo)
open Relay.Early (Mount Patch)
open Relay.Fibre (Live)
open Relay.Canopy (Shape Extends)
open Relay.Forest (has)
open Fixed50.FrontierProof (MapAt Guide Wing Fixed Pair direct arrange)
open LeftmostH (Step)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288
variable {n : Nat} {p : Fin n} {M : ROM.Machine n}
  {c c' : Tape.Cfg n} {z : Word} {x y a b u t : Tree} {i j : Bool}
  {l r : List Tree} {s : Word} {L R A B : Shape}

open Fixed50.View (W V target)
open Fixed50.FrontierProof (domain restrict readAt fixedStart)
open Relay.Forest (Includes Request)
open Relay.Ladder (Add)

def Allowed (p : Fin n) (M : ROM.Machine n) (z : Word) (x : Tree) (L : Shape) :=
  Includes (domain n x) (has L) ∧ ∀ s, has L s=true → ∃ e, target p M z s=some e

def From (p : Fin n) (M : ROM.Machine n) (x : Tree)
    (T : Task (ROM.zero p) (Numbering.normalized p M)) :=
  Path x T.start ∧ W n x=T.read T.start ∧
  ∀ y, Path T.start y → V n y=T.read y

theorem setup (h : Path (atInput p M z) x) :
    ∃ T, From p M x T := by
  obtain ⟨y,k,r,e,_⟩ := Sites.canonical (Screen.localLaw p M z) h
  have b := h.trans r
  let a := ROM.zero p
  let N := Numbering.normalized p M
  have t : Path (atInput a N z) y := by rw [View.normalized] at b;exact b
  exact ⟨root ((FrontierProof.root a N z).down t) (fixedStart a N z t k.settled),
    r,e.trans (readAt b),fun _ j => readAt (b.trans j)⟩

variable {T : Task (ROM.zero p) (Numbering.normalized p M)}

theorem exactRead (h : Path (atInput p M z) x) (f : From p M x T)
    (k : Includes (domain n x) (has L)) :
    V n (render L T)=restrict p M z (has L) := by
  have g := good L T
  have q := h.trans (f.1.trans g.path)
  have incl : View.Includes (T.read (render L T)) (target p M z) := by
    rw [← f.2.2 _ g.path]
    exact fun _ _ d => (Journal.direct (Screen.renamed p M z) q (.nil _) d).1
  rw [f.2.2 _ g.path]
  funext s
  cases a : has L s with
  | false =>
    rw [g.off s a,← f.2.1,restrict,a]
    cases e : W n x s with
    | none => rfl
    | some j =>
      have t := k s (Option.isSome_iff_exists.mpr ⟨j,e⟩)
      rw [a] at t
      contradiction
  | true =>
    rw [restrict,a]
    change T.read (render L T) s=target p M z s
    cases t : target p M z s with
    | some d => exact g.on _ (active p M z) incl s d a t
    | none =>
      cases u : T.read (render L T) s with
      | none => rfl
      | some e => exact (incl s e u).symm.trans t

theorem observed (h : Path (atInput p M z) x) (f : From p M x T)
    (k : Allowed p M z x L) : domain n (render L T)=has L := by
  funext s
  have g := good L T
  have q := h.trans (f.1.trans g.path)
  rw [domain,View.equal q g.fixed.2,exactRead h f k.1,restrict]
  cases a : has L s with
  | false => rfl
  | true =>
    obtain ⟨e,j⟩ := k.2 s a
    rw [j]
    rfl

theorem reflectOrder (h : Path (atInput p M z) x) (f : From p M x T)
    (k : Allowed p M z x L) (u : Allowed p M z x R)
    (r : Path (render L T) (render R T)) : Includes (has L) (has R) := by
  rw [← observed h f k,← observed h f u]
  intro s j
  obtain ⟨e,b⟩ := Option.isSome_iff_exists.mp j
  have q := h.trans (f.1.trans (good L T).path)
  exact Option.isSome_iff_exists.mpr ⟨e,(Journal.promoted (Screen.renamed p M z) q r b).2⟩

theorem pinned (h : Path (atInput p M z) x) (f : From p M x T)
    (k : Allowed p M z x L) (u : Allowed p M z x R) (d : Add s L R) :
    ∃ b, Step (render L T) b ∧ Path b (render R T) ∧ Patch b b ∧
      V n b=V n (render R T) := by
  have v := good L T
  have w := good R T
  obtain ⟨e,t⟩ := u.2 s d.new.2
  have off : T.read (render L T) s=none := by
    rw [← f.2.2 _ v.path,exactRead h f k.1,restrict,d.new.1]; rfl
  have j : T.read (render R T) s=some e := by
    rw [← f.2.2 _ w.path,exactRead h f u.1,restrict,d.new.2,t]; rfl
  obtain ⟨b,i,q,g,y⟩ := instant d T off j
  have a := v.path.trans (.more i (.nil _))
  have law := Screen.renamed p M z
  have old := h.trans (f.1.trans v.path)
  refine ⟨b,i,q,g.2,?_⟩
  funext l
  by_cases m : l=s
  · subst l
    rw [f.2.2 _ a,f.2.2 _ w.path,y]
  have equal : V n (render R T) l=V n (render L T) l := by
    simp only [exactRead h f k.1,exactRead h f u.1,restrict,d.only _ m]
  cases t : V n b l with
  | some e =>
    exact (Journal.retained law (h.trans (f.1.trans a)) q _ _ t).symm
  | none =>
    rw [equal]
    cases b' : V n (render L T) l with
    | none => rfl
    | some e => exact t.symm.trans (Journal.retained law old (.more i (.nil _)) _ _ b')

theorem singleChange (h : Path (atInput p M z) x) (f : From p M x T)
    (k : Allowed p M z x L) (u : Allowed p M z x R) (d : Add s L R) :
    ∃ b, Step (render L T) b ∧ Path b (render R T) ∧
      ∀ y, Path b y → Path y (render R T) →
        V n y=V n (render R T) ∧ W n y=V n (render R T) := by
  obtain ⟨b,i,q,g,e⟩ := pinned h f k u d
  have law := Screen.renamed p M z
  have r := (h.trans (f.1.trans (good L T).path)).trans (.more i (.nil _))
  have endEq := View.equal (r.trans q) (good R T).fixed.2
  refine ⟨b,i,q,?_⟩
  intro y j l
  have v : V n y=V n (render R T) := by
    funext a
    cases t : V n y a with
    | some m => exact (Journal.retained law (r.trans j) l _ _ t).symm
    | none =>
      rw [← e]
      cases u : V n b a with
      | none => rfl
      | some m => exact t.symm.trans (Journal.retained law r j _ _ u)
  refine ⟨v,?_⟩
  funext a
  cases t : W n y a with
  | some m => exact ((congrFun endEq a).symm.trans (Journal.promoted law (r.trans j) l t).2).symm
  | none =>
    rw [← v]
    cases u : V n y a with
    | none => rfl
    | some m => exact t.symm.trans (Journal.contains law (r.trans j) _ _ u)

theorem prefix_section (h : Path (atInput p M z) x) :
    ∃ F : Shape → Tree,
      (∀ L, Includes (domain n x) (has L) →
        Path x (F L) ∧ Patch (F L) (F L) ∧
        W n (F L)=V n (F L) ∧ V n (F L)=restrict p M z (has L)) ∧
      (∀ L R, Includes (has L) (has R) → Path (F L) (F R)) ∧
      (∀ L R, Allowed p M z x L → Allowed p M z x R →
        (Path (F L) (F R) ↔ Includes (has L) (has R))) ∧
      (∀ L R s, Allowed p M z x L → Allowed p M z x R → Add s L R →
        ∃ b, Step (F L) b ∧ Path b (F R) ∧
          ∀ y, Path b y → Path y (F R) → V n y=V n (F R) ∧ W n y=V n (F R)) := by
  obtain ⟨T,f⟩ := setup h
  refine ⟨fun L => render L T,?_,fun _ _ d => forward (Forest.inclusion d) T,
    fun _ _ k u => ⟨reflectOrder h f k u,fun d => forward (Forest.inclusion d) T⟩,
    fun _ _ _ k u d => singleChange h f k u d⟩
  intro L j
  have g := good L T
  have a := f.1.trans g.path
  exact ⟨a,g.fixed.2,View.equal (h.trans a) g.fixed.2,exactRead h f j⟩

end

#print axioms Fixed50.SectionProof.setup
#print axioms Fixed50.SectionProof.exactRead
#print axioms Fixed50.SectionProof.observed
#print axioms Fixed50.SectionProof.reflectOrder
#print axioms Fixed50.SectionProof.pinned
#print axioms Fixed50.SectionProof.singleChange
#print axioms Fixed50.SectionProof.prefix_section
end Fixed50.SectionProof
