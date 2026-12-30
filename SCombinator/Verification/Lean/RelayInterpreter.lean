import RelayDescription

namespace Relay.Description
open Nat.Partrec (Code)
open Sentinel (Bits encode)
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

theorem movePrim : Primrec₂ move := by
  have p : Primrec (fun z : State × Bool => z.1.1) := Primrec.fst.comp .fst
  have q : Primrec (fun z : State × Bool => z.1.2.1) := Primrec.fst.comp (Primrec.snd.comp .fst)
  have a : Primrec (fun z : State × Bool => z.1.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp .fst))
  have b : Primrec (fun z : State × Bool => z.1.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp .fst))
  exact Primrec.cond p
    ((Primrec.const true).pair ((Primrec.const false).pair (a.pair (Primrec.list_cons.comp .snd b))))
    (Primrec.cond q
      ((Primrec.const false).pair ((Primrec.const false).pair ((Primrec.list_cons.comp .snd a).pair b)))
      (Primrec.cond .snd
        ((Primrec.const false).pair ((Primrec.const true).pair (a.pair b)))
        ((Primrec.const true).pair ((Primrec.const false).pair (a.pair b)))))

theorem parsePrim : Primrec parse := by
  have h : Primrec (fun w : Bits => w.foldl move start) :=
    Primrec.list_foldl (h:=fun (_ : Bits) (p : State × Bool) => move p.1 p.2)
      .id (.const start) (movePrim.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂
  have a := Primrec.snd.comp (Primrec.snd.comp h)
  exact (Primrec.list_reverse.comp (Primrec.fst.comp a)).pair
    (Primrec.list_reverse.comp (Primrec.snd.comp a))

noncomputable section
def run (c : Code) (x : Bits) := (Code.eval c (encode x)).map Sentinel.slow

def universal (w : Bits) := run (program (parse w).1) (parse w).2

theorem decompose (c : Code) (x : Bits) :
    universal (packet (body c) x) = run c x := by
  simp only [universal,read,recover]

theorem computable : Partrec universal := by
  have a := programPrim.comp (Primrec.fst.comp parsePrim)
  have b := LinearBridge.codePrim.comp (Primrec.snd.comp parsePrim)
  exact (Code.eval_part.comp a.to_comp b.to_comp).map
    (g:=fun (_ : Bits) (k : ℕ) => Sentinel.slow k)
    (LinearBridge.readPrim.to_comp.comp Computable.snd).to₂

theorem characterize (f : Bits →. Bits) : Partrec f ↔ ∃ c, run c=f := by
  constructor
  · intro h
    obtain ⟨c,e⟩ := Code.exists_code.mp (Partrec.nat_iff.mp (LinearBridge.liftPartrec h))
    refine ⟨c,?_⟩
    funext x
    rw [run,e,LinearBridge.lifted,Sentinel.slowInverse,Part.map_map]
    exact Part.map_id' Sentinel.slowInverse _
  · rintro ⟨c,rfl⟩
    exact (computable.comp (packetPrim.comp (.const (body c)) .id).to_comp).of_eq (decompose c)

end
#print axioms Relay.Description.movePrim
#print axioms Relay.Description.parsePrim
#print axioms Relay.Description.decompose
#print axioms Relay.Description.computable
#print axioms Relay.Description.characterize
end Relay.Description
