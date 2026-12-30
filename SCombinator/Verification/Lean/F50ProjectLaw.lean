import F50ProjectCount

/- Equality of finite observable languages above each reduct. Recording
   a W event does not require the direct reader V to agree at that step. -/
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

theorem silent (q : Path x y) (a : ∀ t, Path x t → Path t y → W n t=W n x) :
    ∃ l, Log n x l y [] := by
  induction q with
  | nil => exact ⟨[],.nil _⟩
  | @more x t y f q ih =>
    have b : W n t=W n x := a _ (.more f (.nil _)) q
    obtain ⟨l,u⟩ := ih (fun r k e => (a r (.more f k) e).trans b.symm)
    exact ⟨t::l,.silent f b u⟩

theorem inserted (b : W n a s=none) (e : Label n)
    (w : W n y=insert (W n a) s e) : New n a y s := by
  refine ⟨⟨e,by rw [w,Relay.Focus.insert,ite_eq_left rfl]⟩,?_⟩
  rintro ⟨d,k⟩
  rw [b] at k
  contradiction

theorem collect (o : Ordered n x J y) : ∃ l, Log n x l y J := by
  induction o with
  | stop a => exact silent a.1 a.2.1
  | next a q f e _ _ ih =>
    obtain ⟨l,j⟩ := silent a.1 a.2.1
    obtain ⟨k,g⟩ := ih
    exact ⟨_,Log.append j (.add q (inserted f _ e) g)⟩

theorem languages (h : Path (atInput p M z) x) :
    Schedule (Numbering.normalized p M) (W n x) J U ↔
      ∃ l y, Log n x l y J ∧ W n y=U := by
  constructor
  · intro d
    obtain ⟨y,a,e,_⟩ := FrontierProof.ordered h d
    obtain ⟨l,t⟩ := collect a
    exact ⟨l,y,t,e⟩
  · rintro ⟨l,y,k,rfl⟩
    exact Log.schedule h k

theorem normalize (h : Path (atInput p M z) x)
    (k : Walk x l t) :
    ∃ J, Log n x l t J ∧ J.Nodup ∧ J.length≤l.length ∧
      (∀ s, s ∈ J ↔ New n x t s) ∧
      (∀ K, Log n x l t K → K=J) ∧
      (∀ k b K, Log n x k b K → W n b=W n t → K.Perm J) ∧
      (∀ j b, Cube.Cost j x b → W n b=W n t → J.length≤j) ∧
      Schedule (Numbering.normalized p M) (W n x) J (W n t) ∧
      ∃ y, Ordered n x J y ∧ W n y=W n t ∧ V n y=W n t := by
  obtain ⟨J,g,u⟩ := project h k
  obtain ⟨d,a⟩ := Log.changes h g
  have v := Log.schedule h g
  exact ⟨J,g,d,g.bound,a,u,fun _ _ _ r e => permutation h r g e,
    fun _ _ c e => lower h g c e.symm,v,FrontierProof.ordered h v⟩

#print axioms Fixed50.Projection.silent
#print axioms Fixed50.Projection.inserted
#print axioms Fixed50.Projection.collect
#print axioms Fixed50.Projection.languages
#print axioms Fixed50.Projection.normalize
end Fixed50.Projection
