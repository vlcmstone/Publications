import F50Truncated

/- Which binary channels can stall in the loader?  Never discard a last
   pair unless at least one further symbol is present.  Consequently a
   nonempty word without a separator stops with one of exactly three tails. -/
namespace Fixed50.Incomplete
open Relay
open Fixed50.FrontRow (front)
open Fixed50.Truncated (Separated)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def Tail (w : Word) : Prop := w=[true] ∨ w=[true,false] ∨ w=[true,true]
def Fails (w : Word) : Prop := ∃ p u, w=Input.raw p ++ u ∧ Tail u

theorem part (w : Word) (h : w≠[]) :
    Separated (.load [] w) ∨ Fails w := by
  match w with
  | [] => contradiction
  | false::z => exact .inl ⟨[],z,rfl⟩
  | [true] => exact .inr ⟨[],[true],rfl,.inl rfl⟩
  | [true,b] =>
    refine .inr ⟨[],[true,b],rfl,.inr ?_⟩
    cases b
    · exact .inl rfl
    · exact .inr rfl
  | true::b::t::r =>
    rcases part (t::r) (by simp) with ⟨p,z,e⟩|⟨p,u,e,d⟩
    · exact .inl ⟨b::p,z,by rw [e]; rfl⟩
    · exact .inr ⟨b::p,u,by rw [e]; rfl,d⟩
termination_by w.length
decreasing_by simp

theorem disjoint (p u : Word) (h : Tail u) :
    ¬Separated (.load [] (Input.raw p ++ u)) := by
  induction p with
  | nil =>
    change ¬ ∃ q z, u=channel q z
    rintro ⟨q,z,d⟩
    cases q with
    | nil =>
      change u=false::z at d
      rcases h with rfl|rfl|rfl <;> cases d
    | cons b q =>
      have len := congrArg List.length d
      rw [lengthChannel,List.length_cons] at len
      rcases h with rfl|rfl|rfl <;> simp only [List.length_cons,List.length_nil] at len <;> omega
  | cons b p ih =>
    rintro ⟨q,z,d⟩
    cases q with
    | nil =>
      change true::b::(Input.raw p++u)=false::z at d
      cases d
    | cons a q =>
      change true::b::(Input.raw p++u)=true::a::channel q z at d
      exact ih ⟨q,z,(List.cons.inj (List.cons.inj d).2).2⟩

theorem read (p u y : Word) (h : u≠[]) :
    Quiet (.load y (Input.raw p++u)) (p.map takeId) (.load (p.reverse++y) u) := by
  induction p generalizing y with
  | nil => exact .nil _ h rfl
  | cons b p ih =>
    have d : Input.raw p ++ u ≠ [] := by simp [h]
    have g : step (.load y (true::b::(Input.raw p++u))) =
        some (takeId b,.load (b::y) (Input.raw p++u)) := by
      cases e : Input.raw p ++ u with
      | nil => exact (d e).elim
      | cons t w => cases b <;> rfl
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .cons _ (List.cons_ne_nil _ _) rfl (by cases b <;> decide) g (ih _)

theorem stalled (y u : Word) (h : Tail u) :
    let b := (u.tail.head?).getD false
    front (.load y u)=some (.take b) ∧ allowed (.take b) (.load y u)=false ∧
    step (.load y u)=none ∧ (Config.load y u).safe := by
  rcases h with rfl|rfl|rfl <;> exact ⟨rfl,rfl,rfl,List.cons_ne_nil _ _⟩

theorem exactFailure (w y : Word) (h : w≠[]) :
    (¬ ∃ js u, Quiet (.load y w) js (.run u)) ↔
      ∃ p v, w=Input.raw p++v ∧ Tail v ∧
        w.length=2*p.length+v.length ∧
        Quiet (.load y w) (p.map takeId) (.load (p.reverse++y) v) ∧
        step (.load (p.reverse++y) v)=none := by
  rw [← Truncated.framing]
  constructor
  · intro g
    obtain ⟨p,u,d,l⟩ := (part w h).resolve_left g
    have e : u≠[] := by rcases l with rfl|rfl|rfl <;> simp
    rw [d]
    refine ⟨p,u,rfl,l,?_,read p u y e,(stalled _ _ l).2.2.1⟩
    have a := lengthChannel p []
    rw [channel,List.length_append] at a
    rw [List.length_append]
    simp only [List.length_nil,List.length_cons] at a
    omega
  · rintro ⟨p,u,rfl,l,_⟩
    exact disjoint p u l

#print axioms Fixed50.Incomplete.part
#print axioms Fixed50.Incomplete.disjoint
#print axioms Fixed50.Incomplete.read
#print axioms Fixed50.Incomplete.stalled
#print axioms Fixed50.Incomplete.exactFailure
end Fixed50.Incomplete
