import RelayAncestry

/- A visible edit needs the final 50. It cannot be retracted, even
   during the writer that separates the last tag from the next cursor. -/
namespace Relay.SignalPath
open Bare Bare.Tree Free
open Canopy (packet Done)
open Service (duo Laws)
open Blocks (Version)
open Fibre (Live Span)
open Search (Bits)
open Look (scan arms spot)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {n : Nat} {v : Version} {p : Fin n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {u w : Bits} {ids : List Nat} {x y z a b : Tree} {i : Bool}

variable {j : Fin n} {r d : Bool} {e : Look.Entry n}

theorem packetEnd (h : ids <+: packet p j r d) (f : 50 ∈ ids) :
    ids=packet p j r d := by
  let l := Events.edit r d :: (ROM.little (ROM.rename p j).val).reverse.map Events.digit
  have k : packet p j r d=l++[50] := rfl
  have g : 50∉l := by
    simp only [l,List.mem_cons,List.mem_map]
    rintro (a|⟨b,_,a⟩)
    · cases r <;> cases d <;> contradiction
    · cases b <;> contradiction
  rw [k] at h ⊢
  by_cases b : ids.length ≤ l.length
  · exact (g ((List.prefix_of_prefix_length_le h (show l <+: l++[50] from ⟨_,rfl⟩) b).subset f)).elim
  · exact h.eq_of_length_le (by rw [List.length_append,List.length_singleton]; omega)

theorem noneYet (b : Hidden [] y) : spot p c y=none := by
  have off := b.2.2
  unfold Beacon.On at off
  simp [spot,b.1,off]

theorem complete (h : Hidden ids y) (t : ids <+: packet p j r d) (a : spot p c y=some e) :
    ids=packet p j r d := by
  by_cases f : ids=[]
  · subst ids;rw [noneYet h] at a;contradiction
  simp only [spot,h.1,f,ite_false] at a
  cases b : Look.decode p ids with
  | none => rw [b] at a; contradiction
  | some z =>
    obtain ⟨z,u,w⟩ := z
    apply packetEnd t
    rw [Look.only b]
    simp [packet,Events.code]

theorem edit (h : (scan y).1=packet p j r d) :
    spot p c y=some (.inr (Tape.move c j r d)) := by
  have b : packet p j r d ≠ [] := by intro f;cases f
  simp [spot,h,b,Look.recover]

theorem terminal (g : Tour [] [] x z) (m : Done v w z)
    (f : Path x y) (obs : spot p c y=some e) :
    e=.inl w ∧ ∀ t, Path y t → spot p c t=some (.inl w) := by
  rcases g.current f with a|⟨i,_,k,b⟩
  · have s := Fibre.stopped (p:=p) (c:=c) m a
    exact ⟨Option.some.inj (obs.symm.trans s),fun _ h => Fibre.stopped m (a.trans h)⟩
  · have eq := k.eq_of_length_le (Nat.zero_le _)
    subst i
    rw [noneYet b] at obs;contradiction

theorem running (law : Laws v) (g : Tour [] (packet p j r d) x z)
    (m : Node v p M u (Tape.move c j r d) (packet p j r d) z)
    (f : Path x y) (obs : spot p c y=some e) :
    e=.inr (Tape.move c j r d) ∧ (Path z y ∨ arms (scan y).2=none) ∧
      ∀ t, Path y t → spot p c t=some (.inr (Tape.move c j r d)) := by
  have ok : ∀ t, Path z t → spot p c t=some (.inr (Tape.move c j r d)) :=
    fun _ h => edit (inspect law m h).1
  rcases g.progress f with a|⟨i,_,k,b,h⟩
  · exact ⟨Option.some.inj (obs.symm.trans (ok y a)),.inl a,fun _ l => ok _ (a.trans l)⟩
  · have eq := complete b k obs
    subst i
    refine ⟨Option.some.inj (obs.symm.trans (edit b.1)),.inr b.2.1,?_⟩
    intro t l
    rcases h t l with a|⟨_,d,k,b⟩
    · exact ok _ a
    · exact edit (b.1.trans (k.eq_of_length_le d.length_le))

#print axioms Relay.SignalPath.packetEnd
#print axioms Relay.SignalPath.complete
#print axioms Relay.SignalPath.terminal
#print axioms Relay.SignalPath.running
end Relay.SignalPath
