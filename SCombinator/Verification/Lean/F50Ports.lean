import RelayAccess

/- New observations at the boundary of the previous memory. The continuations
   are arbitrary, including the guard that follows an edit. -/
namespace Fixed50.Ports
open Bare Bare.Tree Relay Input Packets Access
open Blocks (Version digit)
open Machine (Eval)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable {v : Version} {l r o x addr : List Tree} {d : Bool} {j : Nat}

theorem pastOne (v : Version) (u : Bool) {n : Nat} (h : Bottom.Look r n d) :
    Bottom.Look (digit v u ++ r) (5+n) d := by
  unfold Bottom.Look
  rw [b,List.replicate_add,List.append_assoc]
  exact Digits.skipDigit v u (b n ++ [G,B,B]) r h

/-- Only the first digit must exist. After the separator the test may
    reach the low-empty bottom on R. There is no second pop in that case. -/
theorem secondLow (v : Version) (u : Bool) (w : List Bool)
    (h : Bottom.Empty (Rows.emptyLow j) r) :
    Bottom.Look (payload v (u::w) r) 7 (Rows.test j w 1) := by
  rw [payload,List.flatMap_cons,List.append_assoc]
  exact pastOne v u (Bottom.test v w h 1)

def askSecond := b 8 ++ [G,B,B]
theorem readSecond {u : Bool} {w : List Bool} (h : Port v x addr j (u::w)) :
    Eval A (addr ++ askSecond) x (Rows.test j w 1) [] := by
  obtain ⟨z,f,g⟩ := h
  exact g askSecond (.left (.right (secondLow v u w f)))

def twice (v : Version) := b 11 ++ [emitter v .keep]
theorem popTwo (u t : Bool) (w : List Bool)
    (h : Eval A l (A :: payload v w r) d o) :
    Eval A (twice v ++ l) (A :: payload v (u::t::w) r) d o := by
  have a := echo v .keep l (payload v w r) h
  have g := Digits.skipDigit v t (emitter v .keep :: l) (payload v w r) a
  have k := Digits.skipDigit v u (b 5 ++ (emitter v .keep :: l))
    (digit v t ++ payload v w r) g
  simp only [twice,payload,List.flatMap_cons,List.append_assoc]
  exact .left (.right k)

theorem portTwo {u t : Bool} {w : List Bool} (h : Port v x addr j (u::t::w)) :
    Port v x (addr ++ twice v) j w := by
  obtain ⟨z,f,g⟩ := h
  refine ⟨z,f,?_⟩
  intro l d o e
  rw [List.append_assoc]
  exact g _ (popTwo u t w e)

theorem afterTwo {u t b : Bool} {w : List Bool} (h : Port v x addr j (u::t::b::w)) :
    Eval A ((addr ++ twice v) ++ askSecond) x (Rows.test j w 1) [] :=
  readSecond (portTwo h)

#print axioms Fixed50.Ports.pastOne
#print axioms Fixed50.Ports.secondLow
#print axioms Fixed50.Ports.readSecond
#print axioms Fixed50.Ports.popTwo
#print axioms Fixed50.Ports.portTwo
#print axioms Fixed50.Ports.afterTwo
end Fixed50.Ports
