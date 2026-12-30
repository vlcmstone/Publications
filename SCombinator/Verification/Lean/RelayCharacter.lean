import RelaySignal

/- This converse does not require the compiler, the tape conventions,
   persistence of observations, or the absence of off-image computations. -/
namespace Relay.Character
open Bare
open Syntax (Bits code)
open Schedule (digit)
open _root_.Relay.Signal (Word)
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

def output (y : Bits) : Word := y.map digit ++ [3]
def guess (w : Word) : Bits := (w.take (w.length-1)).map (fun n => decide (n=2))
def decode (w : Word) : Option Bits :=
  if w=output (guess w) then some (guess w) else none

theorem outputPrim : Primrec output := by
  have d : Primrec digit := Primrec.cond .id (.const 2) (.const 1)
  exact Primrec.list_concat.comp
    (Primrec.list_map (g:=fun (_ : Bits) b => digit b) .id (d.comp .snd).to₂) (.const 3)
theorem guessPrim : Primrec guess :=
  Primrec.list_map (g:=fun (_ : Word) n => decide (n=2))
    (Primrec.list_take.comp (Primrec.nat_sub.comp Primrec.list_length (.const 1)) .id)
    (Primrec.eq.comp .snd (.const 2)).decide.to₂
theorem decodePrim : Primrec decode :=
  Primrec.ite (Primrec.eq.comp .id (outputPrim.comp guessPrim))
    (Primrec.option_some.comp guessPrim) (.const none)

theorem left (y : Bits) : guess (output y) = y := by
  have e : (output y).length-1=(y.map digit).length := by simp [output]
  rw [guess,e,output,List.take_left,List.map_map]
  have g : (fun n => decide (n=2)) ∘ digit = id := by funext b; cases b <;> rfl
  rw [g,List.map_id]

theorem checked (w : Word) (y : Bits) : decode w = some y ↔ w=output y := by
  constructor
  · intro h
    unfold decode at h
    split at h
    · rename_i e; rw [← Option.some.inj h]; exact e
    · contradiction
  · rintro rfl; simp [decode,left]

def Graph {α : Type} (seed : α → Tree) (f : α →. Bits) :=
  ∀ x y, y ∈ f x ↔ ∃ i, Stream.read (seed x) i = output y

theorem converse {α : Type} [Primcodable α] (seed : α → Tree) {f : α →. Bits}
    (enc : Computable (fun x => code (seed x))) (law : Graph seed f) : Partrec f := by
  have g : Computable (fun p : α × Nat => Signal.read (code (seed p.1)) p.2) :=
    Signal.readPrim.to_comp.comp (enc.comp Computable.fst) Computable.snd
  refine Syntax.search (fun x i => decode (Signal.read (code (seed x)) i))
    (decodePrim.to_comp.comp g).to₂ ?_
  intro x y
  simp only [law x y,checked,Signal.physical]

#print axioms Relay.Character.outputPrim
#print axioms Relay.Character.decodePrim
#print axioms Relay.Character.left
#print axioms Relay.Character.checked
#print axioms Relay.Character.converse
end Relay.Character
