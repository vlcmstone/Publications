import OrderTrace
namespace Bridge
open Return47 Routes60 Dir Head45 Head45.Term Indexed
set_option maxHeartbeats 6000000
-- Read an actual Carry job in the next Rotor slot.
theorem direct {u q : Term} {r : Wd} (w : Bits) (b : Bool)
    (a : At u (Rotor.controller 0 []) q A [] (Carry.job b w::r)) :
    At u (Rotor.controller 0 []) q B (Rotor.line 0 [])
      ((if b then [Cascade.raw (Grove.cellsOf w)] else []) ++ r) := by
  let v := Grove.cellsOf w
  have x := Rotor.restart 0 [] a
  obtain ⟨z,g,fl,fr⟩ := Carry.chooseRight b (Relay.post v) a0 x
  apply Rotor.restart
  apply la
  cases b
  · exact act (i:=A) (w:=[]) g fl fr
  · have t := act (i:=A) (w:=Indexed.os (v.length+1) ++ [Cascade.raw v]) g fl fr
    simp only [List.append_assoc] at t
    exact Relay.spend v (ra (Cascade.clear v (left (i:=B) (w:=Branch.L v) (zerosL (v.length+1) t))))
theorem expose {u q : Term} {r : Wd} (w : Bits)
    (a : At u (Rotor.controller 0 []) q A [] (Carry.job true w::r)) :
    At u (Rotor.controller 0 []) q B (Spool.body w ++ Rotor.line 0 []) r := by
  rw [← Carry.frame]
  exact Cascade.onceB _ (direct w true a)

-- Both directions can be folded into one stack if the inactive store is bounded.
open OrderTrace
structure Device (Q A : Type) where
  control : Nat → Q
  left : Nat → List A
  right : Nat → List A
  mark : Q → List A → A → Option Nat
  cmd : Q → List A → A → Q × List A × List A
  step : ∀ i x r, right i = x::r →
    let z := cmd (control i) (left i) x
    control (i+1) = z.1 ∧ left (i+1) = z.2.1 ∧ right (i+1) = z.2.2 ++ r
  full : ∀ i, ∃ a s, right i = a::s
variable {Q A : Type}
noncomputable def foldStore (d : Device Q A) (keys : List ((Q × List A) × A))
    (h : ∀ i x r, d.right i = x::r → ((d.control i,d.left i),x) ∈ keys) :
    Trace (Q × List A) A where
  q i := (d.control i,d.left i)
  top i := (d.full i).choose
  tail i := (d.full i).choose_spec.choose
  rule q a := let z := d.cmd q.1 q.2 a; ((z.1,z.2.1),z.2.2)
  advance i := by
    obtain ⟨f,g,j⟩ := d.step i _ _ (d.full i).choose_spec.choose_spec
    exact Prod.ext (Prod.ext f g) (((d.full (i+1)).choose_spec.choose_spec).symm.trans j)
  keys := keys
  covers i := h i _ _ (d.full i).choose_spec.choose_spec
  emit q x := d.mark q.1 q.2 x
theorem finiteKeys (d : Device Q A) (keys : List ((Q × List A) × A))
    (h : ∀ i x r, d.right i = x::r → ((d.control i,d.left i),x) ∈ keys)
    (live : Infinite (foldStore d keys h)) :
    ¬ ∀ i, (out (foldStore d keys h) i).isSome →
      out (foldStore d keys h) i = some (bit (clock (foldStore d keys h) i)) :=
  impossible _ live
#print axioms direct
#print axioms expose
#print axioms finiteKeys
end Bridge
