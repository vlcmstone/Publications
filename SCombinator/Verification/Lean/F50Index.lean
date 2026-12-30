import F50Source
import RelayHalting

/- Optional code prefix on the ordinary input tape. No modification of
   the 50 rows, of the file, or of either observer. The unary part
   indicates the length of the *binary* code, not its value. -/
namespace Fixed50.Index
open Relay
open Nat.Partrec (Code)
open Relay.ROM (little)
open Relay.Halting (unary)
open Encodable (encode)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def smaller (n : Nat) := if n=0 then [] else [n/2]
def merge (n : Nat) (v : List Word) : Option Word :=
  some (if n=0 then [] else decide (n%2=1) :: v.head?.getD [])

theorem smallerPrim : Primrec smaller :=
  Primrec.ite (Primrec.eq.comp .id (.const 0)) (.const [])
    (Primrec.list_cons.comp (Primrec.nat_div.comp .id (.const 2)) (.const []))

theorem mergePrim : Primrec₂ merge := by
  have b : Primrec (fun n : Nat => decide (n%2=1)) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (.const 2)) (.const 1)).decide
  have h : Primrec (fun v : List Word => v.head?.getD []) :=
    Primrec.option_getD.comp Primrec.list_head? (.const [])
  exact (Primrec.option_some.comp (Primrec.ite (Primrec.eq.comp Primrec.fst (.const 0))
    (.const []) (Primrec.list_cons.comp (b.comp Primrec.fst) (h.comp Primrec.snd)))).to₂

theorem digitsPrim : Primrec little := by
  apply Primrec.nat_omega_rec' little (m:=id) Primrec.id smallerPrim mergePrim
  · intro n j a
    by_cases h : n=0
    · simp [smaller,h] at a
    · simp [smaller,h] at a
      subst j
      change n/2<n
      omega
  · intro n
    conv => rhs; rw [little]
    by_cases h : n=0 <;> simp [smaller,merge,h]

def acc (u : Bool × Nat) := bif u.1 then (2*u.2).succ else 2*u.2
theorem accPrim : Primrec acc :=
  Primrec.cond Primrec.fst (Primrec.succ.comp (Primrec.nat_double.comp Primrec.snd))
    (Primrec.nat_double.comp Primrec.snd)
theorem valPrim : Primrec Search.val := by
  have h : Primrec (fun w : Word => w.foldr (fun b v => acc (b,v)) 0) :=
    Primrec.list_foldr (h:=fun (_ : Word) a => acc a) Primrec.id (.const 0)
      (accPrim.comp Primrec.snd).to₂
  apply h.of_eq
  intro w
  induction w with
  | nil => rfl
  | cons b w ih => rw [List.foldr_cons,ih];cases b <;> rfl

def put (v x : Word) := unary v.length ++ true::(v++x)
def width (w : Word) := (w.takeWhile Bool.not).length
def body (w : Word) := (w.dropWhile Bool.not).tail
def header (w : Word) := (body w).take (width w)
def rest (w : Word) := (body w).drop (width w)
def digits (c : Code) := little (encode c)
def frame (c : Code) (x : Word) := put (digits c) x
def number (w : Word) := Denumerable.ofNat Code (Search.val (header w))

theorem putPrim : Primrec₂ put :=
  (Primrec.list_append.comp ((Halting.unaryPrim.comp Primrec.list_length).comp Primrec.fst)
    (Primrec.list_cons.comp (.const true)
      (Primrec.list_append.comp Primrec.fst Primrec.snd))).to₂

theorem framePrim : Primrec₂ frame :=
  (putPrim.comp ((digitsPrim.comp Primrec.encode).comp Primrec.fst) Primrec.snd).to₂
theorem widthPrim : Primrec width :=
  Primrec.list_length.comp (Primrec.list_takeWhile (Primrec.dom_bool Bool.not))
theorem bodyPrim : Primrec body :=
  Primrec.list_tail.comp (Primrec.list_dropWhile (Primrec.dom_bool Bool.not))
theorem restPrim : Primrec rest := Primrec.list_drop.comp widthPrim bodyPrim
theorem numberPrim : Primrec number :=
  (Primrec.ofNat Code).comp (valPrim.comp (Primrec.list_take.comp widthPrim bodyPrim))

theorem splitAtOne (n : Nat) (x : Word) :
    width (unary n ++ true::x) = n ∧ body (unary n ++ true::x) = x := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => exact ⟨congrArg Nat.succ ih.1,ih.2⟩
theorem headerOf (v x : Word) : header (put v x)=v := by
  unfold header put
  rw [(splitAtOne _ _).1,(splitAtOne _ _).2,List.take_left]
theorem restOf (v x : Word) : rest (put v x)=x := by
  unfold rest put
  rw [(splitAtOne _ _).1,(splitAtOne _ _).2,List.drop_left]
theorem recover (c : Code) (x : Word) :
    number (frame c x)=c ∧ rest (frame c x)=x := by
  refine ⟨?_,restOf _ _⟩
  rw [number,frame,headerOf,digits,ROM.value,Denumerable.ofNat_encode]

theorem length (c : Code) (x : Word) :
    (frame c x).length=2*(digits c).length+1+x.length := by
  rw [frame,put,List.length_append,Halting.length,List.length_cons,List.length_append]
  omega

end

#print axioms Fixed50.Index.smallerPrim
#print axioms Fixed50.Index.mergePrim
#print axioms Fixed50.Index.digitsPrim
#print axioms Fixed50.Index.accPrim
#print axioms Fixed50.Index.valPrim
#print axioms Fixed50.Index.putPrim
#print axioms Fixed50.Index.framePrim
#print axioms Fixed50.Index.widthPrim
#print axioms Fixed50.Index.bodyPrim
#print axioms Fixed50.Index.restPrim
#print axioms Fixed50.Index.numberPrim
#print axioms Fixed50.Index.splitAtOne
#print axioms Fixed50.Index.headerOf
#print axioms Fixed50.Index.restOf
#print axioms Fixed50.Index.recover
#print axioms Fixed50.Index.length
end Fixed50.Index
