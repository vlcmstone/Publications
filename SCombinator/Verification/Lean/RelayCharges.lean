import RelayDebris

/- Specialization of the checked open rules, in the slot order of RelayEngine.
   Only x,y,z carry the two additional exclusions. -/
namespace Relay.Debris
open Bare Bare.Tree Input Growth Contract
open Drive (Big)
open Engine (t s d e view plain rho Y K bridge ret twice slots)
open OutputGuard (T F)
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {x y z p q h Q k : Tree} {n m : Nat}

theorem tested (j : Nat) {a : Rule} (e : Table.rules[j]? = some a) : verify a = true :=
  List.all_eq_true.mp all a (List.mem_of_getElem? e)
theorem basic : Cargo A := cargo Engine.base (by intro h; cases h) (by intro h; cases h)
theorem fill (a : Cargo x) (b : Cargo y) (c : Cargo z) (r : Big p)
    (u : Big q) (i : Big h) (g : Big Q) (v : Big k) : Params (slots x y z p q h Q k) := by
  refine ⟨Engine.full a.1 b.1 c.1 r u i g v,?_⟩
  intro j l
  cases j <;> first | contradiction | exact a.2 | exact b.2 | exact c.2

theorem move1 {x h k : Tree} (bx : Cargo x) (bh : Big h) (bk : Big k) :
    Moves 6 (I k [S,T,D3 h] ⊛ x) (k ⊛ cell h x) :=
  certified Table.ok1 (tested 1 rfl) (fill bx basic basic Engine.base Engine.base bh Engine.base bk)
theorem move2 {x : Tree} (bx : Cargo x) :
    Moves 3 (A ⊛ x) (x ⊛ t x) :=
  certified Table.ok2 (tested 2 rfl) (fill bx basic basic Engine.base Engine.base Engine.base Engine.base Engine.base)
theorem move3 {x : Tree} (bx : Cargo x) :
    Moves 25 (B ⊛ x) (x ⊛ d x) :=
  certified Table.ok3 (tested 3 rfl) (fill bx basic basic Engine.base Engine.base Engine.base Engine.base Engine.base)
theorem move4 {x : Tree} (bx : Cargo x) :
    Moves 22 (G ⊛ x) (x ⊛ e x) :=
  certified Table.ok4 (tested 4 rfl) (fill bx basic basic Engine.base Engine.base Engine.base Engine.base Engine.base)
theorem move5 {x y h : Tree} (bx : Cargo x) (hy : Cargo y) (bh : Big h) :
    Moves 3 (cell h x ⊛ y) (h ⊛ view x y) :=
  certified Table.ok5 (tested 5 rfl) (fill bx hy basic Engine.base Engine.base bh Engine.base Engine.base)
theorem move7 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 9 (plain x y ⊛ d z) (y ⊛ d z) :=
  certified Table.ok7 (tested 7 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base)
theorem move8 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 8 (plain x y ⊛ e z) (y ⊛ e z) :=
  certified Table.ok8 (tested 8 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base)
theorem move9 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 9 (view x (t y) ⊛ t z) (x ⊛ t z) :=
  certified Table.ok9 (tested 9 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base)
theorem move10 {x y z p : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) (bp : Big p) :
    Moves 11 (view x (t y) ⊛ rho p z) (x ⊛ rho p z) :=
  certified Table.ok10 (tested 10 rfl) (fill bx hy bz bp Engine.base Engine.base Engine.base Engine.base)
theorem move11 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 11 (view x (t y) ⊛ d z) (y ⊛ d z) :=
  certified Table.ok11 (tested 11 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base)
theorem move12 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 10 (view x (t y) ⊛ e z) (y ⊛ e z) :=
  certified Table.ok12 (tested 12 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base)
theorem move13 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 7 (view x (d y) ⊛ t z) (y ⊛ t z) :=
  certified Table.ok13 (tested 13 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base)
theorem move14 {x y z p : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) (bp : Big p) :
    Moves 9 (view x (d y) ⊛ rho p z) (y ⊛ rho p z) :=
  certified Table.ok14 (tested 14 rfl) (fill bx hy bz bp Engine.base Engine.base Engine.base Engine.base)
theorem move15 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 18 (view x (d y) ⊛ d z) (x ⊛ d z) :=
  certified Table.ok15 (tested 15 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base)
theorem move16 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 17 (view x (d y) ⊛ e z) (x ⊛ e z) :=
  certified Table.ok16 (tested 16 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base)
theorem move17 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 6 (view x (e y) ⊛ t z) (y ⊛ t z) :=
  certified Table.ok17 (tested 17 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base)
theorem move18 {x y z p : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) (bp : Big p) :
    Moves 8 (view x (e y) ⊛ rho p z) (y ⊛ rho p z) :=
  certified Table.ok18 (tested 18 rfl) (fill bx hy bz bp Engine.base Engine.base Engine.base Engine.base)
theorem move19 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 15 (view x (e y) ⊛ d z) (y ⊛ d z) :=
  certified Table.ok19 (tested 19 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base)
theorem move20 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 13 (view x (e y) ⊛ e z) (y ⊛ e z) :=
  certified Table.ok20 (tested 20 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base)
theorem move21 {x z q : Tree} (bx : Cargo x) (bz : Cargo z) (bq : Big q) :
    Moves 12 (Y q x ⊛ d z) (x ⊛ d z) :=
  certified Table.ok21 (tested 21 rfl) (fill bx basic bz Engine.base bq Engine.base Engine.base Engine.base)
theorem move22 {x z q : Tree} (bx : Cargo x) (bz : Cargo z) (bq : Big q) :
    Moves 11 (Y q x ⊛ e z) (x ⊛ e z) :=
  certified Table.ok22 (tested 22 rfl) (fill bx basic bz Engine.base bq Engine.base Engine.base Engine.base)
theorem move23 {y z h : Tree} (hy : Cargo y) (bz : Cargo z) (bh : Big h) :
    Moves 12 (K h y ⊛ d z) (y ⊛ d z) :=
  certified Table.ok23 (tested 23 rfl) (fill basic hy bz Engine.base Engine.base bh Engine.base Engine.base)
theorem move24 {y z h : Tree} (hy : Cargo y) (bz : Cargo z) (bh : Big h) :
    Moves 11 (K h y ⊛ e z) (y ⊛ e z) :=
  certified Table.ok24 (tested 24 rfl) (fill basic hy bz Engine.base Engine.base bh Engine.base Engine.base)
theorem move25 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 9 (ret y (t x) ⊛ t z) (y ⊛ t z) :=
  certified Table.ok25 (tested 25 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base)
theorem move26 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 8 (ret y (t x) ⊛ d z) (y ⊛ d z) :=
  certified Table.ok26 (tested 26 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base)
theorem move27 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 7 (ret y (t x) ⊛ e z) (y ⊛ e z) :=
  certified Table.ok27 (tested 27 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base)
theorem move28 {x y z p : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) (bp : Big p) :
    Moves 16 (ret y (rho p x) ⊛ t z) (p ⊛ t z) :=
  certified Table.ok28 (tested 28 rfl) (fill bx hy bz bp Engine.base Engine.base Engine.base Engine.base)
theorem move29 {x y z p : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) (bp : Big p) :
    Moves 8 (ret y (rho p x) ⊛ d z) (y ⊛ d z) :=
  certified Table.ok29 (tested 29 rfl) (fill bx hy bz bp Engine.base Engine.base Engine.base Engine.base)
theorem move30 {x y z p : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) (bp : Big p) :
    Moves 7 (ret y (rho p x) ⊛ e z) (y ⊛ e z) :=
  certified Table.ok30 (tested 30 rfl) (fill bx hy bz bp Engine.base Engine.base Engine.base Engine.base)
theorem move31 {x q h Q : Tree} (bx : Cargo x) (bq : Big q) (bh : Big h) (bQ : Big Q) :
    Moves 10 (Compile.line Q h q ⊛ t x) (Q ⊛ K h (Y q x)) :=
  certified Table.ok31 (tested 31 rfl) (fill bx basic basic Engine.base bq bh bQ Engine.base)
theorem move32 {x p : Tree} (bx : Cargo x) (bp : Big p) :
    Moves 14 (Orientation.bottom p ⊛ d x) (x ⊛ rho p x) :=
  certified Table.ok32 (tested 32 rfl) (fill bx basic basic bp Engine.base Engine.base Engine.base Engine.base)
theorem move33 {y z h : Tree} (hy : Cargo y) (bz : Cargo z) (bh : Big h) :
    Moves 11 (K h y ⊛ t z) (h ⊛ ret y (t z)) :=
  certified Table.ok33 (tested 33 rfl) (fill basic hy bz Engine.base Engine.base bh Engine.base Engine.base)
theorem move34 {y z p h : Tree} (hy : Cargo y) (bz : Cargo z) (bp : Big p) (bh : Big h) :
    Moves 13 (K h y ⊛ rho p z) (h ⊛ ret y (rho p z)) :=
  certified Table.ok34 (tested 34 rfl) (fill basic hy bz bp Engine.base bh Engine.base Engine.base)
theorem move35 {x z q : Tree} (bx : Cargo x) (bz : Cargo z) (bq : Big q) :
    Moves 13 (Y q x ⊛ t z) (q ⊛ t (bridge x z)) :=
  certified Table.ok35 (tested 35 rfl) (fill bx basic bz Engine.base bq Engine.base Engine.base Engine.base)
theorem move38 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 8 (bridge x z ⊛ d y) (x ⊛ d y) :=
  certified Table.ok38 (tested 38 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base)
theorem move39 {x y z : Tree} (bx : Cargo x) (hy : Cargo y) (bz : Cargo z) :
    Moves 7 (bridge x z ⊛ e y) (x ⊛ e y) :=
  certified Table.ok39 (tested 39 rfl) (fill bx hy bz Engine.base Engine.base Engine.base Engine.base Engine.base)
theorem move41 {x k : Tree} (bx : Cargo x) (bk : Big k) :
    Moves 1 (S ⊛ k ⊛ T ⊛ x) (k ⊛ x) :=
  certified Table.ok41 (tested 41 rfl) (fill bx basic basic Engine.base Engine.base Engine.base Engine.base bk)
theorem move42 {x k : Tree} (bx : Cargo x) (bk : Big k) :
    Moves 2 (twice k ⊛ F ⊛ x) (k ⊛ (F ⊛ x)) :=
  certified Table.ok42 (tested 42 rfl) (fill bx basic basic Engine.base Engine.base Engine.base Engine.base bk)
theorem move43 {x y : Tree} (bx : Cargo x) (hy : Cargo y) :
    Moves 2 (F ⊛ x ⊛ y) (x ⊛ y) :=
  certified Table.ok43 (tested 43 rfl) (fill bx hy basic Engine.base Engine.base Engine.base Engine.base Engine.base)

theorem Moves.thenDo (h : Moves n x y) (g : Moves m y z) : Moves (n+m) x z := by
  obtain ⟨l,c,t⟩ := h
  obtain ⟨r,d,u⟩ := g
  exact ⟨r++l,fun f e => (List.mem_append.mp e).elim (d f) (c f),
    by rw [← Growth.cat]; exact Drive.comp t (Drive.append u l)⟩
theorem Runs.refl (x : Tree) : Runs x x := ⟨0,[],by simp [Silent],.nil _⟩
theorem Runs.trans (h : Runs x y) (g : Runs y z) : Runs x z := by
  obtain ⟨_,i⟩ := h
  obtain ⟨_,j⟩ := g
  exact ⟨_,i.thenDo j⟩

theorem reach (h : LargePath 2 n x y) : Free.Path x y := by
  induction h with
  | nil => exact .nil _
  | go f _ _ ih => exact .more (Free.headStep f) ih
theorem safe (h : LargePath 2 n x y) (s : Markers.safe x) : Markers.safe y := by
  induction h with
  | nil => exact s
  | go f _ _ ih => exact ih (Markers.closed (Free.headStep f) s)

theorem fields {l : List Tree} (s : Markers.safe (chain x l)) :
    ∀ t ∈ l, Markers.safe t := by
  induction l generalizing x with
  | nil => simp
  | cons u l ih =>
    intro t h
    rcases List.mem_cons.mp h with rfl|e
    · exact (Detach.under l (t:=x ⊛ _) s).2.1
    · exact ih (x:=x ⊛ u) s t e

theorem surround {l r a w} (d : Silent l) (s : ∀ t ∈ l, Markers.safe t)
    (e : Detach.Both r a w) : Detach.Both (l++r) a w := by
  induction l with
  | nil => exact e
  | cons x l ih =>
    obtain ⟨u,j⟩ := d x List.mem_cons_self
    have q := ih (fun z k => d z (List.mem_cons_of_mem _ k))
      (fun z k => s z (List.mem_cons_of_mem _ k))
    exact ⟨.admin x (s x List.mem_cons_self) j q.1,.admin x u.1 q.2⟩

theorem Moves.applyTo {l a w} (h : Moves n x y) (e : Detach.Both l a w)
    (s : Markers.safe (chain x l)) :
    ∃ r, Detach.Both r a w ∧ LargePath 2 n (chain x l) (chain y r) ∧ Markers.safe (chain y r) := by
  obtain ⟨r,p,t⟩ := h
  have g : LargePath 2 n (chain x l) (chain y (r++l)) := by
    rw [← Growth.cat]
    exact Drive.append t l
  have f := safe g s
  exact ⟨r++l,surround p (fun z k => fields f z (List.mem_append.mpr (.inl k))) e,g,f⟩

#print axioms Relay.Debris.tested
#print axioms Relay.Debris.fill
#print axioms Relay.Debris.Moves.thenDo
#print axioms Relay.Debris.safe
#print axioms Relay.Debris.surround
#print axioms Relay.Debris.Moves.applyTo
#print axioms Relay.Debris.move1
#print axioms Relay.Debris.move2
#print axioms Relay.Debris.move3
#print axioms Relay.Debris.move4
#print axioms Relay.Debris.move5
#print axioms Relay.Debris.move7
#print axioms Relay.Debris.move8
#print axioms Relay.Debris.move9
#print axioms Relay.Debris.move10
#print axioms Relay.Debris.move11
#print axioms Relay.Debris.move12
#print axioms Relay.Debris.move13
#print axioms Relay.Debris.move14
#print axioms Relay.Debris.move15
#print axioms Relay.Debris.move16
#print axioms Relay.Debris.move17
#print axioms Relay.Debris.move18
#print axioms Relay.Debris.move19
#print axioms Relay.Debris.move20
#print axioms Relay.Debris.move21
#print axioms Relay.Debris.move22
#print axioms Relay.Debris.move23
#print axioms Relay.Debris.move24
#print axioms Relay.Debris.move25
#print axioms Relay.Debris.move26
#print axioms Relay.Debris.move27
#print axioms Relay.Debris.move28
#print axioms Relay.Debris.move29
#print axioms Relay.Debris.move30
#print axioms Relay.Debris.move31
#print axioms Relay.Debris.move32
#print axioms Relay.Debris.move33
#print axioms Relay.Debris.move34
#print axioms Relay.Debris.move35
#print axioms Relay.Debris.move38
#print axioms Relay.Debris.move39
#print axioms Relay.Debris.move41
#print axioms Relay.Debris.move42
#print axioms Relay.Debris.move43
end Relay.Debris
