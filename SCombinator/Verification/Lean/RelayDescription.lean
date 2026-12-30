import RelayLinear
import RelayInput

/- A binary description followed by an unescaped payload. The leading
   one of the positive code is implicit. Each program bit b prints 1b
   and a single 0 ends the description. No padding on the data. -/
namespace Relay.Description
open Nat.Partrec (Code)
open Sentinel (Bits encode)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem positive (n : Nat) (h : 0<n) : ∃ w, encode w=n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases v : n=1
    · exact ⟨[],v.symm⟩
    obtain ⟨w,r⟩ := ih (n/2) (by omega) (by omega)
    refine ⟨w++[decide (n%2=1)],?_⟩
    rw [Sentinel.append,r]
    by_cases g : n%2=1 <;> simp [Sentinel.push,g] <;> omega

def body (c : Code) := Sentinel.read (Encodable.encode c + 1)
def program (w : Bits) : Code := Denumerable.ofNat Code (encode w - 1)
theorem recover (c : Code) : program (body c)=c := by
  obtain ⟨w,e⟩ := positive (Encodable.encode c+1) (by omega)
  rw [program,body,← e,Sentinel.inverse,e,Nat.add_sub_cancel,Denumerable.ofNat_encode]

theorem width (c : Code) : (body c).length=(Encodable.encode c+1).log2 := by
  obtain ⟨w,e⟩ := positive (Encodable.encode c+1) (by omega)
  rw [body,← e,Sentinel.inverse]
  have k := Sentinel.linear w
  omega

theorem bodyPrim : Primrec body := by
  have p : Primrec (fun c : Code => Encodable.encode c+1) :=
    Primrec.nat_add.comp Primrec.encode (.const 1)
  apply (LinearBridge.readPrim.comp p).of_eq
  intro c
  obtain ⟨w,e⟩ := positive (Encodable.encode c+1) (by omega)
  change Sentinel.slow (Encodable.encode c+1) = Sentinel.read (Encodable.encode c+1)
  rw [← e,Sentinel.slowInverse,Sentinel.inverse]

theorem programPrim : Primrec program :=
  (Primrec.ofNat Code).comp (Primrec.nat_sub.comp LinearBridge.codePrim (.const 1))

def packet (w x : Bits) := Input.raw w ++ false :: x

theorem cost (w x : Bits) : (packet w x).length=2*w.length+1+x.length := by
  have h : (Input.raw w).length=2*w.length := by
    unfold Input.raw
    induction w <;> simp [*]
    omega
  rw [packet,List.length_append,h,List.length_cons]
  omega

theorem packetPrim : Primrec₂ packet :=
  (Primrec.list_append.comp (Input.primRaw.comp Primrec.fst)
    (Primrec.list_cons.comp (.const false) Primrec.snd)).to₂

abbrev State := Bool × Bool × Bits × Bits
def start : State := (false,false,[],[])
def move (s : State) (b : Bool) : State :=
  let u := s.2.2.1
  let v := s.2.2.2
  bif s.1 then (true,false,u,b::v)
  else bif s.2.1 then (false,false,b::u,v)
  else bif b then (false,true,u,v) else (true,false,u,v)

def parse (w : Bits) : Bits × Bits :=
  let s := w.foldl move start
  (s.2.2.1.reverse,s.2.2.2.reverse)

theorem scanned (w x a : Bits) :
    (packet w x).foldl move (false,false,a,[]) =
      (true,false,w.reverse++a,x.reverse) := by
  induction w generalizing a with
  | nil =>
    have f (y r : Bits) : y.foldl move (true,false,a,r) = (true,false,a,y.reverse++r) := by
      induction y generalizing r with
      | nil => rfl
      | cons b y ih =>
        rw [List.reverse_cons,List.append_assoc]
        exact ih (b::r)
    change x.foldl move (true,false,a,[]) = (true,false,a,x.reverse)
    simpa using f x []
  | cons b w ih =>
    rw [List.reverse_cons,List.append_assoc]
    exact ih (b::a)

theorem read (w x : Bits) : parse (packet w x) = (w,x) := by
  simp only [parse,start,scanned,List.append_nil,List.reverse_reverse]

theorem injective {w x u v : Bits} (e : packet w x=packet u v) : w=u ∧ x=v := by
  have a := congrArg parse e
  rwa [read,read,Prod.mk.injEq] at a

#print axioms Relay.Description.positive
#print axioms Relay.Description.recover
#print axioms Relay.Description.width
#print axioms Relay.Description.bodyPrim
#print axioms Relay.Description.programPrim
#print axioms Relay.Description.cost
#print axioms Relay.Description.packetPrim
#print axioms Relay.Description.scanned
#print axioms Relay.Description.read
#print axioms Relay.Description.injective
end Relay.Description
