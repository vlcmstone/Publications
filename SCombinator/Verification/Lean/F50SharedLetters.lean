import F50Subterms

/- The two loader writers already place every lateral digit
   operand in the controller, which also occurs in the bottom. -/
namespace Fixed50.Sharing
open Bare Bare.Tree Relay Physical
open Relay.Input (A B G U I op D3 load cell)
open OutputGuard (T)
noncomputable section
open scoped Classical
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
variable {x y t a b : Tree} {d : Nat}

open Relay.Packets (Packet pack adjusted)

theorem saved (q : Tree) : Under q (Compile.save q) :=
  (((inner q [T]).right S).right S).right _

theorem lineTail (g h q : Tree) : Under q (Compile.line g h q) :=
  (saved q).trans (arg g (show Compile.save q ∈
    [S,Compile.save q,T,S,app Orientation.W (U (U h))] by simp))

theorem lineHead (g h q : Tree) : Under h (Compile.line g h q) :=
  ((((same h).right S).right S).right Orientation.W).trans
    (arg g (show app Orientation.W (U (U h)) ∈
      [S,Compile.save q,T,S,app Orientation.W (U (U h))] by simp))

theorem present {i : Line} {l : List Line} (p : i ∈ l) :
    Under (stamp i (pen i)) (program l) := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    rw [program]
    rcases List.mem_cons.mp p with e|e
    · subst i
      exact lineHead _ _ _
    · exact (ih e).trans (lineTail _ _ _)

theorem takeWriter (u : Bool) : Under (writer .load (.take u)) Z := by
  have m : Line.take u ∈ rows := by
    apply List.mem_append.mpr
    left
    apply List.mem_append.mpr
    right
    cases u <;> simp
  have v : stamp (.take u) (pen (.take u)) = writer .load (.take u) := by
    cases u <;> rfl
  rw [← v]
  exact (present m).trans kept.1

theorem packet {q : Packet} {l : List Packet} (m : q ∈ l) (v : x ∈ q.front)
    (u : Bool) (n : Nat) : x ∈ (pack u n l).2 := by
  induction l generalizing u n with
  | nil => contradiction
  | cons k l ih =>
    rw [pack]
    apply List.mem_append.mpr
    rcases List.mem_cons.mp m with e|e
    · subst q
      left
      unfold adjusted
      exact List.mem_append.mpr (.inl (List.mem_append.mpr
        (.inl (List.mem_append.mpr (.inr v)))))
    · right
      exact ih e _ _

theorem containsEmitter (s : Phase) (e : Action) :
    Under (emitter (e.edit 0)) (writer s e) := by
  let d := rows.length + off e.dest 5 - off e.dest 0 + off s 0
  let p := lane e.dest (e.edit 0) d (guards e.dest 0 0 rows).2 0
  have k : p ∈ plan s e :=
    List.mem_append.mpr (.inr (List.mem_map.mpr ⟨0,by decide,rfl⟩))
  have g : ∃ t ∈ p.front, Under (emitter (e.edit 0)) t := by
    let r := e.edit 0
    let h := if pushed r then 6 else 1
    let l := Input.mass B (d-1+h+1) ++ [G] ++ Packets.b (pay r) ++ [emitter r]
    have m : emitter r ∈ l := List.mem_append.mpr (.inr (List.mem_singleton.mpr rfl))
    exact ⟨op B l,List.mem_cons_self,(field B m).triple⟩
  obtain ⟨t,v,h⟩ := g
  have w : t ∈ (parts s e).1 ++ (parts s e).2 :=
    List.mem_append.mpr (.inr (packet k v true 0))
  exact h.trans (field A w).triple

theorem alphabet {u : Bool} (k : a ∈ Blocks.digit .balanced u) : Under (D3 a) Z := by
  have g : Under (op A (Packets.lead .balanced u ++ Blocks.digit .balanced u)) Z := by
    have h := (containsEmitter .load (.take u)).trans (takeWriter u)
    cases u <;> exact h
  exact (field A (List.mem_append.mpr (.inr k))).trans g

end

#print axioms Fixed50.Sharing.lineTail
#print axioms Fixed50.Sharing.lineHead
#print axioms Fixed50.Sharing.present
#print axioms Fixed50.Sharing.takeWriter
#print axioms Fixed50.Sharing.packet
#print axioms Fixed50.Sharing.containsEmitter
#print axioms Fixed50.Sharing.alphabet
end Fixed50.Sharing
