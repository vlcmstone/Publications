import RelayTotal
import RelayProjection
import RelayHeader

/- Unpadded productivity uses only the first choice, even with different
   records for the two choices. The two copies of the cap need not agree. -/
namespace Relay.Preserve
open Bare Bare.Tree OutputGuard Free Input
open Blocks (Version)
open LeftmostH (ar)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {x y z : Tree} {l r : List Tree}

def Rigid (a : Tree) := ∀ t, Path a t → t = a
def Fixed (xs : List Tree) := ∀ t ∈ xs, Rigid t

theorem leaf : Rigid S := fun _ h => Shield.fixed h
theorem unary (h : Rigid x) : Rigid (U x) := by
  intro t p
  obtain ⟨a,rfl,k⟩ := Shield.unary p
  exact congrArg U (h _ k)
theorem binary (h : Rigid x) (g : Rigid y) : Rigid (app (U x) y) := by
  intro t p
  obtain ⟨a,b,rfl,k,u⟩ := Shield.pair p
  exact (congrArg (fun q => app (U q) b) (h _ k)).trans (congrArg (app (U x)) (g _ u))
theorem nil : Fixed [] := by intro t h; cases h
theorem cons : Fixed (x::l) ↔ Rigid x ∧ Fixed l := by simp [Fixed]
theorem cat : Fixed (l++r) ↔ Fixed l ∧ Fixed r := by
  constructor
  · intro h
    exact ⟨fun _ e => h _ (List.mem_append.mpr (.inl e)),
      fun _ e => h _ (List.mem_append.mpr (.inr e))⟩
  · rintro ⟨a,b⟩ t e
    exact (List.mem_append.mp e).elim (a t) (b t)
theorem reps (h : Rigid x) (n : Nat) : Fixed (List.replicate n x) := by
  induction n with
  | zero => exact nil
  | succ n ih => rw [List.replicate_succ]; exact cons.mpr ⟨h,ih⟩
theorem tee : Rigid T := unary leaf
theorem eff : Rigid F := binary leaf leaf
theorem aa : Rigid A := binary eff tee
theorem base : Rigid baseTree := binary (binary tee leaf) leaf
theorem triple (h : Rigid x) : Rigid (D3 x) := unary (unary (unary h))
theorem inst (h : Rigid x) (a : Fixed l) : Rigid (I x l) := by
  induction l with
  | nil => exact h
  | cons y l ih =>
    obtain ⟨u,v⟩ := cons.mp a
    exact binary (unary (ih v)) u
attribute [local simp] leaf nil cons cat tee eff aa
theorem bb : Rigid B := inst base (by simp [triple leaf])
theorem gg : Rigid G := inst base (by simp [unary eff])
theorem make (h : Rigid x) (a : Fixed l) : Rigid (op x l) := by
  induction l generalizing x with
  | nil => exact h
  | cons y l ih =>
    obtain ⟨u,v⟩ := cons.mp a
    exact ih (inst h (by simp [triple u] : Fixed [S,T,D3 y])) v
theorem copies (h : Rigid x) (n : Nat) : Fixed (mass x n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rw [mass]; exact nil
    | 1 => rw [mass]; exact cons.mpr ⟨h,nil⟩
    | k+2 =>
      rw [mass]
      split
      · exact cons.mpr ⟨make h (ih _ (by omega)),nil⟩
      · exact cat.mpr ⟨ih _ (by omega),cons.mpr ⟨h,nil⟩⟩

attribute [local simp] bb gg
theorem fixedTile (h s k : Nat) : Fixed (tile h s k) := by
  have v := make aa (reps aa s)
  have w := make bb (l:=mass B (h+s+1) ++ [G,B,op A (List.replicate s A)])
    (by simp [v,copies bb])
  simp [tile,w,reps bb,reps aa]
theorem fixedDigit (v : Version) (b : Bool) : Fixed (Blocks.digit v b) := by
  cases v with
  | relay => cases b <;> simp [Blocks.digit,letters,fixedTile]
  | balanced =>
    have w : Rigid (op B [B]) := make bb (by simp)
    have z : Rigid (op B [G,B]) := make bb (by simp)
    have d : Rigid (op B [op B [B]]) := make bb (by simp [w])
    have e : Rigid (op A [A]) := make aa (by simp)
    have f : Rigid (op A [op B [B]]) := make aa (by simp [w])
    cases b
    · exact cat.mpr ⟨cat.mpr ⟨cat.mpr ⟨cons.mpr ⟨make bb (by simp [w]),nil⟩,
        reps aa _⟩,cons.mpr ⟨make aa (by simp [f]),nil⟩⟩,reps aa _⟩
    · exact cat.mpr ⟨cat.mpr ⟨cat.mpr ⟨cons.mpr ⟨make aa (by simp [z]),nil⟩,
        reps aa _⟩,cons.mpr ⟨make aa (by simp [d,e]),nil⟩⟩,reps aa _⟩
theorem digits (v : Version) (w : List Bool) : Fixed (w.flatMap (Blocks.digit v)) := by
  induction w with
  | nil => exact nil
  | cons b t ih => rw [List.flatMap_cons]; exact cat.mpr ⟨fixedDigit v b,ih⟩

open Packets
theorem asFixed (n : Nat) : Fixed (a n) := reps aa n
theorem bsFixed (n : Nat) : Fixed (b n) := reps bb n
theorem guardsFixed (q : Rows.Pc) (pos gap : Nat) (t : List Rows.Row) :
    Fixed ((guards q pos gap t).1.flatMap rawPacket) := by
  induction t generalizing pos gap with
  | nil => exact nil
  | cons i t ih =>
    rw [guards]
    split
    · have h : Fixed (ask i pos gap).front := by
        unfold ask
        dsimp only
        exact cons.mpr ⟨make bb (by simp [copies bb,bsFixed]),nil⟩
      change Fixed ((ask i pos gap :: (guards q (pos+1) 0 t).1).flatMap rawPacket)
      rw [List.flatMap_cons]
      exact cat.mpr ⟨by simp [rawPacket,h,asFixed],ih _ _⟩
    · exact ih _ _
theorem holdFixed (h : Nat) : Fixed (Hold.whole h) := by
  have e : Rigid Hold.E := make aa (by simp)
  have p : Rigid (Hold.P h) := make bb (by simp [Hold.pay,copies bb,e])
  simp [Hold.whole,p,asFixed]
theorem initialFixed (v : Version) (n : Nat) : Fixed (initial v n) := by
  rw [Header.form]
  simp [Header.headPart,Header.first,Header.lanes,holdFixed,guardsFixed,asFixed]
theorem bank (v : Version) (r w : List Bool) : Fixed (Compile.data v r w) := by
  simp [Compile.data,Compile.front,Compile.rear,Compile.romEnd,Compile.internal,
    initialFixed,digits,fixedTile]

theorem dataPath (h : Path (BinaryShell.data x) z) :
    ∃ t, z = BinaryShell.data t ∧ Path x t := by
  obtain ⟨a,b,rfl,u,v⟩ := Shield.pair h
  rw [Shield.fixed u]
  exact ⟨_,rfl,v⟩
theorem padPath (h : Path (Boot.pad x) z) :
    ∃ t, z = Boot.pad t ∧ Path x t := by
  obtain ⟨a,b,rfl,u,v⟩ := Shield.pair h
  have e : a = Boot.key 0 := by
    cases u with
    | nil => rfl
    | more s _ => exact ((Boot.rigid 0).1 _ s).elim
  obtain ⟨t,rfl,k⟩ := dataPath v
  exact ⟨t,congrArg (fun q => app (app S q) (BinaryShell.data t)) e,k⟩
theorem loadPath (h : Fixed l) (p : Path (load l x) z) :
    ∃ t, z = load l t ∧ Path x t := by
  induction l generalizing z with
  | nil => exact ⟨_,rfl,p⟩
  | cons u l ih =>
    obtain ⟨v,f⟩ := cons.mp h
    change Path (app (U (U (U u))) (BinaryShell.data (U (load l x)))) z at p
    obtain ⟨a,b,rfl,j,k⟩ := Shield.pair p
    have d := unary (unary v) _ j
    obtain ⟨_,rfl,w⟩ := dataPath k
    obtain ⟨_,rfl,e⟩ := Shield.unary w
    obtain ⟨t,rfl,g⟩ := ih f e
    exact ⟨t,congrArg (fun q => app (app S q) (BinaryShell.data (U (load l t)))) d,g⟩

theorem lastField (h : Rel (l ++ [x]) r) :
    ∃ (ys : List Tree) (u : Tree), r=ys++[u] ∧ ys.length=l.length ∧ Path x u := by
  induction l generalizing r with
  | nil =>
    change Rel [x] r at h
    cases h with
    | cons p tail =>
      cases tail
      exact ⟨[],_,rfl,rfl,p⟩
  | cons a t ih =>
    rw [List.cons_append] at h
    cases h with
    | @cons _ b _ _ _ tail =>
      obtain ⟨ys,u,rfl,e,g⟩ := ih tail
      exact ⟨b::ys,u,rfl,by rw [List.length_cons,List.length_cons,e],g⟩

theorem widthArgs (t : Tree) : (args t []).length = ar t := by
  have h := LeftmostH.width S (args t [])
  rw [show Contract.chain S (args t []) = t from Contract.build t [],ar,Nat.zero_add] at h
  exact h.symm

theorem protect {a : Tree} {R : List Bool → Prop} (d : JointGraph.Both a R)
    (t : Tree) (i : Nat) :
    ∃ b, orbit (app a t) i = some (app b t) ∧ 3 ≤ ar b := by
  have ext : ∀ j b, orbit a j = some b →
      orbit (app a t) j = some (app b t) := by
    intro j
    induction j with
    | zero => intro b g; simp [orbit] at g; subst b; rfl
    | succ j ih =>
      intro b g
      obtain ⟨u,_,e,_⟩ := Total.evolve d j
      rw [orbit,e] at g
      change H u = some b at g
      rw [orbit,ih u e]
      exact (Growth.delta g [t]).1
  obtain ⟨b,_,h,_⟩ := Total.evolve d i
  exact ⟨b,ext i _ h,Total.active d h⟩

theorem shape {c b : Tree} {R : List Bool → Prop}
    (d : JointGraph.Both (BinaryShell.seed c b) R) (h : Path (Boot.seed c b) z) :
    ∃ (ys : List Tree) (u : Tree), Path b u ∧
      ((ys.length=2 ∧ args z []=ys++[BinaryShell.data u]) ∨
       (3≤ys.length ∧ args z []=ys++[Boot.pad u])) := by
  obtain ⟨i,t,e,k⟩ := Cone.factorAll h
  cases i with
  | zero =>
    simp [orbit] at e
    subst t
    change Rel ([BinaryShell.program c,Boot.marker 0] ++ [BinaryShell.data b]) (args z []) at k
    obtain ⟨ys,u,eq,len,p⟩ := lastField k
    obtain ⟨v,rfl,g⟩ := dataPath p
    exact ⟨ys,v,g,.inl ⟨len,eq⟩⟩
  | succ i =>
    have first : H (Boot.seed c b) = some (app (BinaryShell.seed c b) (Boot.pad b)) := rfl
    obtain ⟨v,f,g⟩ := protect d (Boot.pad b) i
    rw [Free.shift first,f] at e
    cases e
    change Rel (args v ([]++[Boot.pad b])) (args z []) at k
    rw [BinaryShell.argCat] at k
    obtain ⟨ys,u,eq,len,p⟩ := lastField k
    obtain ⟨a,rfl,hp⟩ := padPath p
    exact ⟨ys,a,hp,.inr ⟨by rw [len,widthArgs]; exact g,eq⟩⟩

def bankTerm (v : Version) (r w : List Bool) :=
  load (Compile.data v r w) (Orientation.bottom (Compile.controller v))

theorem unpadded (v : Version) {n : Nat} (p : Fin n) (M : ROM.Machine n)
    (trailer w : List Bool) :
    JointGraph.Both (BinaryShell.seed (Compile.controller v)
      (bankTerm v (Cycle.image p M trailer) w)) (LogProof.Result (M false) (Contract.input p w)) := by
  have e (r : List Bool) : bankTerm v r w = Blocks.body v (Compile.store v r) w := by
    unfold bankTerm Compile.data
    rw [Compile.concat]
    rfl
  rw [e]
  have s := BinaryLift.lift (Refine.source p M trailer w
    (Local.realization (Certificate.lines v) (Cycle.image p M trailer) w))
  refine ⟨s,fun y => ?_⟩
  obtain ⟨h,l,t,g⟩ := BinaryLift.functional s y
  obtain ⟨a,b,c⟩ := BinaryLift.first s y
  exact ⟨h,l,t,g,a,b,c,BinaryLift.eventual s y,BinaryLift.parallel s y⟩

theorem physical (v : Version) {n : Nat} (p : Fin n) (M : ROM.Machine n)
    (trailer w : List Bool) (t : Tree)
    (h : Path (Compile.machine v (Cycle.image p M trailer) w) t) :
    ∃ (ys : List Tree) (cap : Tree), Path (Orientation.bottom (Compile.controller v)) cap ∧
      let u := load (Compile.data v (Cycle.image p M trailer) w) cap
      (ys.length=2 ∧ args t []=ys++[BinaryShell.data u]) ∨
      (3≤ys.length ∧ args t []=ys++[Boot.pad u]) := by
  obtain ⟨ys,b,e,k⟩ := shape (unpadded v p M trailer w) h
  obtain ⟨a,rfl,g⟩ := loadPath (bank v (Cycle.image p M trailer) w) e
  exact ⟨ys,a,g,k⟩

#print axioms Relay.Preserve.bank
#print axioms Relay.Preserve.loadPath
#print axioms Relay.Preserve.lastField
#print axioms Relay.Preserve.protect
#print axioms Relay.Preserve.shape
#print axioms Relay.Preserve.unpadded
#print axioms Relay.Preserve.physical
end Relay.Preserve
