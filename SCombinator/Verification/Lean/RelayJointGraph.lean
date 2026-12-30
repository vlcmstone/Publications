import RelayCertificate

/- The post machine is chosen before the version and the input.
   Source gives active prefixes of unbounded length in the negative case. -/
namespace Relay.JointGraph
open Bare Compile Blocks
open Standard (Words)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def Both (a : Tree) (r : Words → Prop) : Prop :=
  BinaryLift.Source a r ∧ ∀ w, Root.ContractOf a r w

theorem tape (v : Version) {n : Nat} (T : Tape.TM n) (q : Fin n) (x : Words)
    {r : Words → Prop} (d : ∀ w, LogProof.Result T (Contract.input q x) w ↔ r w) :
    Both (machine v (rom T q) x) r := by
  have eq : LogProof.Result T (Contract.input q x) = r := funext (fun w => propext (d w))
  rw [← eq]
  exact ⟨Certificate.source v T q x,Certificate.graph v T q x⟩

theorem silent {a : Tree} {r : Words → Prop} (h : Both a r) (d : ¬∃ w, r w) :
    (∀ i, ∃ n b, i<n ∧ Beacon.Trace n a b ∧ 3 ≤ LeftmostH.ar b) ∧
    ∀ z, Free.Path a z → ¬ Beacon.On z ∧ ¬ BareEvent.flat z := by
  refine ⟨h.1.divergence d,?_⟩
  intro z p
  have no : ¬ Beacon.On z :=
    fun u => d ⟨_,(h.2 (Interfaces.stream z)).2.2.1.mpr ⟨z,p,u,rfl⟩⟩
  exact ⟨no,fun e => no (((h.2 []).2.2.2.2.1 z p).2 e)⟩

def same (f : Words →. Words) :=
  ∃ (n : ℕ) (T : Tape.TM n) (q : Fin n), ∀ (v : Version) x,
    Both (machine v (rom T q) (Standard.input x))
      (fun w => ∃ y, y ∈ f x ∧ w=LinearBridge.literal y)

theorem words (f : Words →. Words) : Partrec f ↔ same f := by
  constructor
  · intro h
    obtain ⟨n,q,M,g⟩ := LinearBridge.linearPost h
    refine ⟨n+n,PostBridge.compile M,PostBridge.base q,fun v x => tape v _ _ _ (fun w => ?_)⟩
    exact (Input.bridge M q (LinearBridge.literal x) w).symm.trans (g x w)
  · rintro ⟨n,T,q,g⟩
    apply (Certificate.partrec .balanced f).mpr
    refine ⟨n,T,q,?_⟩
    intro x w
    unfold Transfer.tree
    rw [exactSeed]
    exact ((g .balanced x).2 w).1.symm

theorem machines {α β : Type} [Primcodable α] [Primcodable β] {F : α →. β} (h : Partrec F) :
    ∃ (n : ℕ) (T : Tape.TM n) (q : Fin n), ∀ (v : Version) x,
      Both (machine v (rom T q) (Input.raw (StandardBridge.coded x)))
        (fun w => ∃ y, y ∈ F x ∧ w=StandardBridge.coded y) := by
  let f : ℕ →. ℕ := fun k =>
    Part.bind (Encodable.decode (α:=α) k) (fun u => (F u).map Encodable.encode)
  have a : Partrec f := Partrec.nat_iff.mpr h
  obtain ⟨n,p,M,g⟩ := StandardBridge.post a
  refine ⟨n+n,PostBridge.compile M,PostBridge.base p,fun v x => tape v _ _ _ (fun w => ?_)⟩
  have e : f (Encodable.encode x) = Part.map Encodable.encode (F x) := by
    simp [f,Encodable.encodek]
  unfold StandardBridge.coded
  rw [← Input.bridge,g,e]
  constructor
  · rintro ⟨k,b,r⟩
    obtain ⟨y,d,rfl⟩ := (Part.mem_map_iff _).mp b
    exact ⟨y,d,r⟩
  · rintro ⟨y,d,r⟩
    exact ⟨_,Part.mem_map Encodable.encode d,r⟩

theorem universal :
    ∃ (n : ℕ) (T : Tape.TM n) (q : Fin n), ∀ (v : Version) (c : Nat.Partrec.Code) (x : ℕ),
      Both (machine v (rom T q) (Input.raw (StandardBridge.coded (c,x))))
        (fun w => ∃ y, y ∈ Nat.Partrec.Code.eval c x ∧ w=StandardBridge.coded y) := by
  have h : Partrec (fun p : Nat.Partrec.Code × ℕ => Nat.Partrec.Code.eval p.1 p.2) :=
    Nat.Partrec.Code.eval_part
  obtain ⟨n,T,q,g⟩ := machines h
  exact ⟨n,T,q,fun v c x => g v (c,x)⟩
end

#print axioms Relay.JointGraph.tape
#print axioms Relay.JointGraph.silent
#print axioms Relay.JointGraph.words
#print axioms Relay.JointGraph.machines
#print axioms Relay.JointGraph.universal
end Relay.JointGraph
