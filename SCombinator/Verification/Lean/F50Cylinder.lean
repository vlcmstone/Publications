import F50Effects

/- Isolation of the local semantic obligations. Neither mask union,
   monotonicity of the promoted view, nor global injectivity occurs
   among the hypotheses. The client must supply the actual observer
   and discharge every field on its reachable contexts. -/
namespace Fixed50.Residue
open Bare Bare.Tree Free Relay
open Relay.Early (Seek Good Opened Clear)
open Relay.Look (arms scan)
open Fixed50.Cube (Mask idle)
open Fixed50.Backwards (Kept)
open Growth (leaves)
open Contract (chain)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

def Parallel (x t : Tree) := ∃ f d m, Ink x f d ∧ f m=t
structure Cylinder (K : Type) where
  valid : K → Tree → Prop
  read : K → Tree → Word → Prop
  directAt : K → Tree → Prop
  next : K → Bool → K
  kept : ∀ {c x}, valid c x → Kept x
  search : ∀ {c x}, valid c x → Good x
  finalAt : ∀ {c x y t}, valid c x → Seek x y → Path y t → ¬ Clear t
  columns : ∀ {c x}, valid c x → Stable x (directAt c)
  retain : ∀ {c x a b}, valid c x → Path x a → Path a b → directAt c a → directAt c b
  gate : ∀ {c x y}, valid c x → Seek x y → ¬Opened y → Stable y Opened
  fixedGate : ∀ {c x y a b}, valid c x → Seek x y → ¬Opened y →
    Path y a → Path a b → Opened a → Opened b
  fresh : ∀ {c x y t u}, valid c x → Seek x y → ¬Opened y →
    Path x t → Seek t u → Parallel y u →
    (read c t [] ↔ directAt c t ∨ Opened u) ∧ (∀ b s, ¬read c t (b::s))
  armsAt : ∀ {c x y a b}, valid c x → Seek x y →
    arms (Relay.Look.scan y).2=some (a,b) → valid (next c false) a ∧ valid (next c true) b
  paired : ∀ {c x y a b t u v r s}, valid c x → Seek x y →
    arms (Relay.Look.scan y).2=some (a,b) → y=chain (app a b) r →
    Path x t → Path a u → Path b v → Rel r s → Seek t (chain (app u v) s) →
    read c t [] ∧
    (∀ z, read c t (false::z) ↔ read (next c false) u z) ∧
    (∀ z, read c t (true::z) ↔ read (next c true) v z)

variable {K : Type} (C : Cylinder K) {c : K} {x y : Tree} {d : List Nat} {f : Mask → Tree}

theorem reduce (n : Nat) (size : leaves x < n) (v : C.valid c x)
    (p : Ink x f d) (h : d.Nodup) : Panel (fun m => C.read c (f m)) := by
  induction n generalizing c x f d with
  | zero => omega
  | succ n ih =>
    have g := C.search v
    have k := C.kept v
    obtain ⟨y,s⟩ := (g _ (.nil _)).1
    obtain ⟨u,e,j,r⟩ := seek s k g p (fun _ q => C.finalAt v s q)
    by_cases active : Opened y
    · obtain ⟨a,b,t⟩ := active
      obtain ⟨sa,sb⟩ := Backwards.shrink s k t
      obtain ⟨va,vb⟩ := C.armsAt v s t
      obtain ⟨aa,ab⟩ := ordered t
      obtain ⟨l,w,i,o,z,tail,l₀,r₀,dis,form,eq⟩ := split j aa ab
      obtain ⟨li,ri,_⟩ := List.nodup_append.mp dis
      have L := ih (by omega : leaves a < n) va l₀ li
      have R := ih (by omega : leaves b < n) vb r₀ ri
      have obs (m : Mask) := C.paired v s t form (p.path m) (l₀.path m)
        (r₀.path m) (eq m).1 ((eq m).2 ▸ r m)
      have left : side (fun m => C.read c (f m)) false =
          (fun m => C.read (C.next c false) (l m)) :=
        funext (fun m => funext (fun z => propext ((obs m).2.1 z)))
      have right : side (fun m => C.read c (f m)) true =
          (fun m => C.read (C.next c true) (w m)) :=
        funext (fun m => funext (fun z => propext ((obs m).2.2 z)))
      refine .opened (fun m => (obs m).1) (left.symm ▸ L) (right.symm ▸ R) ?_
      rw [left,right]
      exact privateSide l₀ r₀ dis _ _
    · have a := direct p (C.directAt c) (C.columns v)
        (fun _ _ h g => C.retain v h g)
      have b := direct j Opened (C.gate v s active)
        (fun _ _ h g => C.fixedGate v s active h g)
      have law (m : Mask) := C.fresh v s active (p.path m) (r m) ⟨_,_,m,j,rfl⟩
      exact .closed _ _ a b (fun m => (law m).1) (fun m => (law m).2)

theorem cylinder_union (v : C.valid c x) (p : Unrestricted x f d) (h : d.Nodup) :
    (∀ s m, C.read c (f m) s ↔ C.read c x s ∨ ∃ j, m j=true ∧ C.read c (f (one j)) s) ∧
    (∀ j a b, C.read c (f (one j)) a → ¬ C.read c x a →
      C.read c (f (one j)) b → ¬ C.read c x b → a=b) ∧
    (∀ m a b, C.read c (f m) (a++b) → ¬ C.read c x (a++b) → b≠[] → C.read c x a) := by
  have law := reduce C (leaves x+1) (Nat.lt_succ_self _) v (start p h) h
  have eq : f idle=x := p.quiet (fun _ _ => rfl)
  refine ⟨?_,?_,?_⟩
  · intro s m
    have u := union law s m
    dsimp only at u
    rw [eq] at u
    exact u
  · intro j a b ha na hb nb
    exact atomic law j a b ⟨ha,by dsimp only; rw [eq]; exact na⟩ ⟨hb,by dsimp only; rw [eq];exact nb⟩
  · intro m a b ha na ne
    have u := ancestors law m a b ⟨ha,by dsimp only; rw [eq];exact na⟩ ne
    rw [eq] at u
    exact u

#print axioms Fixed50.Residue.reduce
#print axioms Fixed50.Residue.cylinder_union
end Fixed50.Residue
