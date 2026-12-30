import RouteEdges
namespace RouteLink
open RouteEdges RouteCPU RouteCompile RouteSerial
open Routes60 (Wd)
open WordMachine (Test Scan Run)
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

/-- History is defined before any word test. Only admissible operations of
    the logical stack program are used. No assumption about S is present. -/
inductive Bank : State → Wd → Prop
 | load (w : Bits) : Bank (beginState w) (memory w)
 | put {s t : State} {r : Wd} {e : Edge} : Bank s r →
     first s = some e → applyEdit s e = some t → Bank t ((compiled e).add ++ r)

def Routing := ∀ {s r}, Bank s r → ∀ e ∈ rules, Test (compiled e) r (test s e)

variable {s t : State} {r : Wd} {i j : Nat} {w : Bits} {e : Edge}
theorem emitted (h : applyEdit s e = some t) : t.o = s.o ++ (compiled e).bit.toList := by
  unfold applyEdit at h
  cases hx : change s.x e.x <;> simp [hx] at h
  cases hy : change s.y e.y <;> simp [hy] at h
  cases hr : change s.r e.r <;> simp [hr] at h
  cases hl : change s.l e.l <;> simp [hl] at h
  cases hq : change s.q e.q <;> simp [hq] at h
  cases hz : change s.z e.z <;> simp [hz] at h
  subst t
  change _ = _ ++ e.bit.toList
  cases e.bit <;> simp

theorem searched (L : List Edge) (h : ∀ a ∈ L, Test (compiled a) r (test s a)) :
    Scan r (L.map compiled) ((L.find? (test s)).map compiled) := by
  induction L with
  | nil => exact .done
  | cons a l ih =>
    have u := h a (by simp)
    have v := ih (fun i g => h i (by simp [g]))
    cases b : test s a <;> rw [b] at u
    · simpa [List.find?,b] using Scan.skip u v
    · simpa [List.find?,b] using Scan.take (s:=l.map compiled) u

theorem scan (h : Routing) (b : Bank s r) :
    Scan r RouteLines.program ((first s).map compiled) := by
  rw [program]
  exact searched rules (h b)

theorem relay (h : Routing) (g : Steps s i t)
    (b : Bank s r) (u : Run RouteLines.program (memory w) j r s.o) :
    ∃ v, Bank t v ∧ Run RouteLines.program (memory w) (j+i) v t.o := by
  induction g generalizing r j with
  | nil => exact ⟨_,b,u⟩
  | @go s a c i f _ ih =>
    rw [identical] at f
    have d := scan h b
    cases z : first s with
    | none => rw [z] at f; contradiction
    | some e =>
      rw [z] at d f
      have v : applyEdit s e = some a := f
      have m := Run.step u d
      rw [← emitted v] at m
      rw [show j+(i+1)=j+1+i by omega]
      exact ih (.put b z v) m

theorem transport (h : Routing) (g : Steps (beginState w) i t) :
    ∃ v, Bank t v ∧ Run RouteLines.program (memory w) i v t.o := by
  simpa using relay h g (.load w) (j:=0) (w:=w) .zero

theorem word (h : Routing) {y : Bits} (g : Graph w y) : RouteLines.result w y := by
  obtain ⟨i,t,d,f⟩ := g
  obtain ⟨v,b,u⟩ := transport h d
  have p := scan h b
  rw [last t f.1] at p
  rw [← f.2]
  exact ⟨i,v,u,p⟩

open Head45 Head45.Term
open Bare (Tree)
open Contract (chain)
open Beacon
theorem active {s : WordMachine.Program} {l : Wd}
    (v : WordMachine.Valid s) (c : clean l) {i j : Nat} {r : Wd} {w : Bits}
    (a : Run s l j r w) (lt : i < j) :
    ∃ n b, i<n ∧ Trace n (WordMachine.machine s l) b ∧ 3 ≤ LeftmostH.ar b := by
  obtain ⟨x,k,d,g,_⟩ := WordMachine.progress a v
  obtain ⟨r,q,o,y⟩ := g (WordMachine.well v) (Beacon.init (WordMachine.bootOK v c) [] (by simp [Beacon.tail])) .nil
  refine ⟨k,_,by omega,y,?_⟩
  have aux (a : Tree) (rs : List Tree) : LeftmostH.ar a ≤ LeftmostH.ar (chain a rs) := by
    induction rs generalizing a with
    | nil => exact Nat.le_refl _
    | cons b rs ih => exact Nat.le_trans (Nat.le_succ _) (ih (.app a b))
  apply Nat.le_trans _ (aux _ r)
  cases s
  · exact (by decide : 3 ≤ 7)
  · exact (by decide : 3 ≤ 4)


theorem simulate (h : Routing) {n : Nat} (M : Tape.TM n) (p : Fin n) (x : Bits) :
   RouteTransfer.Sim RouteLines.ctrl (serialize M p x) (RouteCPU.source M p x) := by
  let l := memory (serialize M p x)
  have v : WordMachine.Valid RouteLines.program := RouteCompile.valid RouteLines.listing
  have c : clean l := (RouteCompile.safe _).1
  suffices BinaryLift.Source (WordMachine.machine RouteLines.program l) (RouteCPU.source M p x) by
    unfold l at this
    rw [RouteCompile.init] at this
    exact this
  refine ⟨fun _ a => WordMachine.success v c (word h (forward a)),?_⟩
  intro bad i
  obtain ⟨_,_,u,d⟩ := diverges bad (i+1)
  obtain ⟨_,_,a⟩ := transport h d
  exact active v c a u

open Bare Bare.Tree OutputGuard Free Contract Interfaces BareEvent PersistentCone
theorem full (h : Routing) {n : Nat} (M : Tape.TM n) (p : Fin n) (x y : Bits) :
 let u := RouteLines.seed (serialize M p x)
 SizeH.nodes u = 3197733 + 15168*(serialize M p x).length ∧
 (RouteCPU.source M p x y ↔ Answer orbit u y) ∧ (RouteCPU.source M p x y ↔ Answer LeftmostH.iter u y) ∧
 (RouteCPU.source M p x y ↔ ∃ t, Path u t ∧ On t ∧ stream t = y) ∧
 (∀ t z, Path u t → On t → Path t z → On z ∧ stream z = stream t ∧ RouteCPU.source M p x (stream t)) ∧
 (∀ f : Nat → Tree, f 0 = u → (Fair f ∨
    ((∀ i, Path (f i) (f (i+1))) ∧ Cofinal Path u f)) →
    (RouteCPU.source M p x y ↔ ∃ j, ∀ k, j ≤ k → On (f k) ∧ stream (f k) = y)) ∧
 (RouteCPU.source M p x y ↔ ∃ j, ∀ k, j ≤ k → On (rounds u k) ∧ stream (rounds u k) = y) ∧
 (∀ a, Path u a → (flat a ↔ fast a = true) ∧ (flat a → On a)) ∧
 (∀ a b c, Path u a → flat a → H a = some b → Path b c → ¬ flat c) ∧
 (RouteCPU.source M p x y ↔ ∃ i t, orbit u i = some t ∧ LeftmostH.iter u i = some t ∧
   flat t ∧ On t ∧ stream t = y ∧
   (∀ j, j<i → ∀ v, (orbit u j = some v ∨ LeftmostH.iter u j = some v) → ¬ On v) ∧
   (∀ j v, (orbit u j = some v ∨ LeftmostH.iter u j = some v) → flat v → i=j ∧ t=v)) :=
  RouteTransfer.full _ _ _ _ RouteExact.controlSize (simulate h M p x)

#print axioms emitted
#print axioms scan
#print axioms transport
#print axioms word
#print axioms simulate
#print axioms full
end RouteLink
