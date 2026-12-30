import RelayInput
import RelayConverse
import RelayLinear

/- The physical simulation below is an explicit hypothesis. All instances
   of this implication must specify one static layout independent of x. -/
namespace Relay.Standard
open Bare Input Syntax
noncomputable section
set_option maxHeartbeats 1500000
abbrev Words := List Bool
local notation "lit" => LinearBridge.literal
def step (z : Words × Words) := (z.1.drop 13,z.2 ++ [z.1.getD 3 false])
def loop (z : Words × Words) (n : ℕ) :=
  Nat.rec (motive:=fun _ => Words × Words) z (fun _ a => step a) n
theorem loopSucc (z : Words × Words) (n : ℕ) : loop z (n+1) = loop (step z) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg step ih
theorem loopPrim : Primrec₂ loop := by
  have j : Primrec step := (Primrec.list_drop.comp (.const 13) Primrec.fst).pair
    (Primrec.list_concat.comp Primrec.snd ((Primrec.list_getD false).comp Primrec.fst (.const 3)))
  exact Primrec.nat_rec (g:=fun (_ : Words × Words) (p : ℕ × Words × Words) => step p.2)
    Primrec.id (j.comp (Primrec.snd.comp Primrec.snd)).to₂
def out (w : Words) := (loop (w.drop 26,[]) ((w.drop 26).length/13)).2
theorem outPrim : Primrec out := by
  have d : Primrec (fun w : Words => w.drop 26) := Primrec.list_drop.comp (.const 26) .id
  exact Primrec.snd.comp (loopPrim.comp (d.pair (.const []))
    (Primrec.nat_div.comp (Primrec.list_length.comp d) (.const 13)))

theorem cycleBlock (b : Bool) (x r : Words) :
    step (LinearBridge.block b ++ x,r) = (x,r++[b]) := by cases b <;> rfl
theorem recoverBlocks (x r : Words) :
    loop (x.flatMap LinearBridge.block,r) x.length = ([],r++x) := by
  induction x generalizing r with
  | nil => simp [loop]
  | cons a t ih =>
    rw [List.flatMap_cons,List.length_cons,loopSucc,cycleBlock,ih]
    simp
theorem recoverWord (x : Words) : out (lit x) = x := by
  have d : (lit x).drop 26 = x.flatMap LinearBridge.block := by
    change (LinearBridge.introBits ++ x.flatMap LinearBridge.block).drop
      LinearBridge.introBits.length = _
    rw [List.drop_left]
  rw [out,d,LinearBridge.blockLength,show 13*x.length/13=x.length by omega,recoverBlocks]
  rfl

def input (x : Words) := raw (lit x)
def tree (c : Static) (x : Words) := Input.seed c (input x)
theorem treePrim (c : Static) : Primrec (fun x => code (tree c x)) :=
  (encoder c).comp (primRaw.comp LinearBridge.primLiteral)
theorem treeSize (c : Static) (x : Words) :
    SizeH.nodes (tree c x) = SizeH.nodes (Input.seed c []) + 23712*(x.length+2) := by
  unfold tree input
  rw [framed,← LinearBridge.substitution,LinearBridge.linear]
  omega

def Graph (c : Static) (f : Words →. Words) :=
  ∀ x w, Beacon.Answer orbit (tree c x) w ↔ ∃ z, z ∈ f x ∧ w=lit z

theorem reverse {f : Words →. Words} (c : Static) (h : Graph c f) : Partrec f := by
  apply decoded (tree c) out (treePrim c).to_comp outPrim.to_comp
  intro x y
  constructor
  · intro j
    exact ⟨lit y,(h x _).mpr ⟨y,j,rfl⟩,recoverWord _⟩
  · rintro ⟨w,j,rfl⟩
    obtain ⟨z,k,rfl⟩ := (h x w).mp j
    rw [recoverWord]
    exact k

abbrev Layout := ∀ n : ℕ, Tape.TM n → Fin n → Static
def Simulates (compile : Layout) : Prop :=
  ∀ n T q x, let c := compile n T q
    BinaryLift.Source (BinaryShell.core c.program (rhs c x))
      (LogProof.Result T (Contract.input q x))
def realizes (compile : Layout) (f : Words →. Words) :=
  ∃ (n : ℕ) (T : Tape.TM n) (q : Fin n), Graph (compile n T q) f

theorem transport {compile : Layout} (h : Simulates compile)
    (n) (T : Tape.TM n) (q : Fin n) (x w : Words) :
    LogProof.Result T (Contract.input q x) w ↔
      Beacon.Answer orbit (Input.seed (compile n T q) x) w :=
  (BinaryLift.functional (Boot.source (h n T q x)) w).1

theorem equivalence {compile : Layout} (h : Simulates compile) (f : Words →. Words) :
    Partrec f ↔ realizes compile f := by
  constructor
  · intro g
    obtain ⟨n,q,M,v⟩ := LinearBridge.linearPost g
    refine ⟨n+n,PostBridge.compile M,PostBridge.base q,fun x w => ?_⟩
    exact (transport h _ _ _ (input x) w).symm.trans
      ((Input.bridge M q (lit x) w).symm.trans (v x w))
  · rintro ⟨n,T,q,v⟩
    exact reverse _ v

theorem numbers {compile : Layout} (h : Simulates compile) {f : ℕ →. ℕ} (a : Partrec f) :
    ∃ (n : ℕ) (T : Tape.TM n) (q : Fin n), ∀ x w,
    Beacon.Answer orbit (Input.seed (compile n T q) (raw (StandardBridge.io x))) w ↔
      ∃ y, y ∈ f x ∧ w=StandardBridge.io y := by
  obtain ⟨n,p,M,v⟩ := StandardBridge.post a
  refine ⟨n+n,PostBridge.compile M,PostBridge.base p,fun x w => ?_⟩
  exact (transport h _ _ _ _ w).symm.trans
    ((Input.bridge M p (StandardBridge.io x) w).symm.trans (v x w))

theorem generic {compile : Layout} (h : Simulates compile)
    {α β : Type} [Primcodable α] [Primcodable β] {F : α →. β} (a : Partrec F) :
    ∃ (n : ℕ) (T : Tape.TM n) (q : Fin n), ∀ (x : α) w,
    Beacon.Answer orbit (Input.seed (compile n T q) (raw (StandardBridge.coded x))) w ↔
      ∃ y, y ∈ F x ∧ w=StandardBridge.coded y := by
  let g : ℕ →. ℕ := fun k =>
    Part.bind (Encodable.decode (α:=α) k) (fun u => (F u).map Encodable.encode)
  have hg : Partrec g := Partrec.nat_iff.mpr a
  obtain ⟨n,T,q,b⟩ := numbers h hg
  refine ⟨n,T,q,fun x w => ?_⟩
  have e : g (Encodable.encode x) = Part.map Encodable.encode (F x) := by
    simp [g,Encodable.encodek]
  unfold StandardBridge.coded
  rw [b,e]
  constructor
  · rintro ⟨k,v,r⟩
    obtain ⟨y,d,rfl⟩ := (Part.mem_map_iff _).mp v
    exact ⟨y,d,r⟩
  · rintro ⟨y,d,r⟩
    exact ⟨_,Part.mem_map Encodable.encode d,r⟩

theorem universal {compile : Layout} (h : Simulates compile) :
    ∃ (n : ℕ) (T : Tape.TM n) (q : Fin n), ∀ (c : Nat.Partrec.Code) (x : ℕ) w,
    Beacon.Answer orbit (Input.seed (compile n T q) (raw (StandardBridge.coded (c,x)))) w ↔
      ∃ y, y ∈ Nat.Partrec.Code.eval c x ∧ w=StandardBridge.coded y := by
  have a : Partrec (fun p : Nat.Partrec.Code × ℕ => Nat.Partrec.Code.eval p.1 p.2) :=
    Nat.Partrec.Code.eval_part
  obtain ⟨n,T,q,b⟩ := generic h a
  exact ⟨n,T,q,fun c x w => b (c,x) w⟩

end
#print axioms Relay.Standard.numbers
#print axioms Relay.Standard.generic
#print axioms Relay.Standard.universal
#print axioms Relay.Standard.outPrim
#print axioms Relay.Standard.recoverWord
#print axioms Relay.Standard.treePrim
#print axioms Relay.Standard.treeSize
#print axioms Relay.Standard.reverse
#print axioms Relay.Standard.transport
#print axioms Relay.Standard.equivalence
end Relay.Standard
