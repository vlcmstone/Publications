import F50Stationary
import F50TailLaw

/- Complete tail from the first signalled state, including the flat
   step out of it. Equal growth tails need not have equal outputs. -/
namespace Fixed50.AgreementAfter
open Bare Relay Physical Free
open Growth (leaves)
open OutputGuard (J)
open Fixed50.Receipt (First extract)
open Fixed50.ReceiptRoot (Replay)
open Fixed50.Result (tree)
open Fixed50.Observable (state bits decodeBits)
open Fixed50.TailLaw (jump stream duplicate)
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 12288

structure Tail (a : Tree) (i : Nat) (v : Tree) : Prop where
  arguments : duplicate a i = duplicate v 0
  jumps : stream a i = jump v
  parity : ∀ j, bits a (i+j) = bits a i ++ bits v j
  size : ∀ j, leaves (state a (i+j)) + leaves v = leaves (state a i) + leaves (state v j)
  nodes : ∀ j, SizeH.nodes (state a (i+j)) + SizeH.nodes v =
    SizeH.nodes (state a i) + SizeH.nodes (state v j)

variable {a t u z : Tree} {i n : Nat} {q : Fin n} {T : Tape.TM n} {p x y : Word}
  {f : Word →. Word}

theorem ofCut {v : Tree} {r : List Tree} (h : Fibre.Live v)
    (e : orbit a i = some (Contract.chain v r)) : Tail a i v :=
  ⟨TailLaw.arguments h e,TailLaw.sequence h e,TailLaw.splice h e,
   TailLaw.balance h e,TailLaw.serialized h e⟩

theorem terminal (e : First (tree p x) i t) (v : Replay p (Standard.input x) t) :
    Tail (tree p x) i J := by
  obtain ⟨r,h,_⟩ := TerminalView.form (p:=p) (z:=Standard.input x) e v
  exact ofCut (r:=Beacon.flag :: Start.request (extract t) :: r)
    Fibre.never (e.1.2.1.trans (congrArg some h))

/-- If free steps have changed the clock, subsequent head growth is
    governed by that reduct, whose syntax the inverse actually recovers. -/
theorem resumed (e : First (tree p x) i t) (v : Replay p (Standard.input x) t)
    (path : Path (tree p x) u) (live : Beacon.On u) :
    ∃ c, Seam.inspect u = some c ∧ Path J c.clock ∧
      Path (extract t) c.carrier ∧ Tail u 0 c.clock ∧
      ∀ j, Seam.inspect (state u j) = some ⟨state c.clock j,c.carrier,c.notes⟩ := by
  obtain ⟨r,d,h,_⟩ := TerminalView.suffix (p:=p) (z:=Standard.input x) e v
  have b := (FinalCone.illuminated d u).mp ⟨path,live⟩
  have k := FinalCone.valid h.2 (extract t)
  obtain ⟨c,q,eq,f⟩ := Seam.separate k b
  have g := Seam.valid k q
  let l := Beacon.flag :: Start.request c.carrier :: c.notes
  have start : orbit u 0 = some (Contract.chain c.clock l) := congrArg some eq
  refine ⟨c,f,q.1,q.2.1,ofCut g.1 start,fun j => ?_⟩
  have e₁ := TailLaw.frame g.1 start j
  rw [Nat.zero_add] at e₁
  rw [e₁]
  exact Seam.inverse (a:=⟨state c.clock j,c.carrier,c.notes⟩) g.2

theorem data (s : WordRoot.Program q T f) (x y : Word) :
    let p := file q (Blocks.twin T)
    let a := tree p x
    y ∈ f x ↔ ∃ i t, Stationary.Stable a p x y i t ∧ Tail a i J ∧
      ∀ j, decodeBits (bits a i ++ bits J j) = some y := by
  let p := file q (Blocks.twin T)
  let a := tree p x
  dsimp only
  have r : y ∈ f x ↔ ∃ i t, Stationary.Stable a p x y i t := Stationary.reach s x y
  refine r.trans ?_
  constructor
  · rintro ⟨k,b,h⟩
    have tail := terminal (p:=p) (x:=x) h.1 h.2.1
    refine ⟨k,b,h,tail,fun j => ?_⟩
    rw [← tail.parity]
    exact (h.2.2.1.2.1 (k+j) (Nat.le_add_right k j)).2.1
  · rintro ⟨k,b,h,_⟩
    exact ⟨k,b,h⟩

theorem fixed (f : Word →. Word) :
    Partrec f ↔ ∃ (n : Nat) (T : Tape.TM n) (q : Fin n),
      let p := file q (Blocks.twin T)
      WordRoot.Program q T f ∧
      ∀ x y, y ∈ f x ↔ ∃ i t, Stationary.Stable (tree p x) p x y i t ∧
        Tail (tree p x) i J ∧
        ∀ j, decodeBits (bits (tree p x) i ++ bits J j) = some y := by
  constructor
  · intro h
    obtain ⟨n,T,q,s⟩ := WordRoot.compile h
    exact ⟨n,T,q,s,data s⟩
  · rintro ⟨n,T,q,s,_⟩
    exact (WordRoot.direct f).mpr ⟨n,T,q,s⟩

end

#print axioms Fixed50.AgreementAfter.ofCut
#print axioms Fixed50.AgreementAfter.terminal
#print axioms Fixed50.AgreementAfter.resumed
#print axioms Fixed50.AgreementAfter.data
#print axioms Fixed50.AgreementAfter.fixed
end Fixed50.AgreementAfter
