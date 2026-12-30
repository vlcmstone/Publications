import F50Load

/- A source has two instructions per state, not four. The start
   state is numbered zero. Targets are little-endian bit lists.
   A missing instruction and a transition to state zero are distinct. -/
namespace Fixed50.Source
open Relay
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

abbrev Cell := Option (Word × Bool × Bool)
abbrev Code := List Cell
def payload (a : Word × Bool × Bool) : Word := a.2.1 :: a.2.2 :: a.1.reverse
def bits (a : Cell) : Word := Option.casesOn a [] payload
def doubles (a : Cell) : List Word := [bits a,bits a]
def serialize (A : Code) := Search.file (A.flatMap doubles)

theorem primPayload : Primrec payload :=
  Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.list_reverse.comp Primrec.fst))
theorem primBits : Primrec bits :=
  Primrec.option_casesOn (g:=fun (_ : Cell) a => payload a) Primrec.id (.const [])
    (primPayload.comp Primrec.snd).to₂
theorem primDoubles : Primrec doubles :=
  Primrec.list_cons.comp primBits (Primrec.list_cons.comp primBits (.const []))

def quoted (w : Word) : Word := w.flatMap (fun b => [false,b]) ++ [true]
theorem quoteEq (w : Word) : quoted w = Search.pack w := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (fun x => false::b::x) ih
theorem primPack : Primrec Search.pack := by
  have p : Primrec quoted :=
    Primrec.list_append.comp
      (Primrec.list_flatMap (g:=fun (_ : Word) b => [false,b]) Primrec.id
        ((Primrec.dom_bool (fun b => [false,b])).comp Primrec.snd).to₂) (.const [true])
  exact p.of_eq quoteEq
theorem primFile : Primrec serialize :=
  Primrec.list_flatMap (g:=fun (_ : Code) b => Search.pack b)
    (Primrec.list_flatMap (g:=fun (_ : Code) a => doubles a) Primrec.id
      (primDoubles.comp Primrec.snd).to₂)
    (primPack.comp Primrec.snd).to₂

def mass (A : Code) := (A.map (fun a => (bits a).length)).sum
theorem packLength (w : Word) : (Search.pack w).length = 2*w.length+1 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [Search.pack,List.length_cons,ih]
    omega
theorem length (A : Code) : (serialize A).length = 2*A.length+4*mass A := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    have e : serialize (a::A) = Search.pack (bits a) ++
        (Search.pack (bits a) ++ serialize A) := rfl
    rw [e,List.length_append,List.length_append,packLength,ih,List.length_cons]
    have m : mass (a::A) = (bits a).length + mass A := by
      simp only [mass,List.map_cons,List.sum_cons]
    rw [m]
    omega

variable {n : Nat}
def cell (q : Fin n) (v : Option (Fin n × Bool × Bool)) : Cell :=
  v.map (fun a => (ROM.little (ROM.rename q a.1).val,a.2))
theorem spell (q : Fin n) (v : Option (Fin n × Bool × Bool)) :
    bits (cell q v) = ROM.record q v := by
  cases v with
  | none => rfl
  | some a => rcases a with ⟨s,w,d⟩; rfl

def instr (q : Fin n) (T : Tape.TM n) (i : Fin (2*n)) : Cell :=
  let s : Fin n := ⟨i.val/2, by have := i.isLt; omega⟩
  cell q (T (ROM.rename q s) (decide (i.val%2=1)))
def listing (q : Fin n) (T : Tape.TM n) : Code := List.ofFn (instr q T)

theorem pairRows {m n : Nat} (a : Fin m → Cell) (v : Fin n → Word)
    (h : n=2*m) (g : ∀ (i : Fin m) (j : Fin n), j.val/2=i.val → bits (a i)=v j) :
    (List.ofFn a).flatMap doubles=List.ofFn v := by
  induction m generalizing n with
  | zero =>
    have : n=0 := by omega
    subst n
    simp
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => omega
      | succ n =>
        have u := g 0 0 (by simp)
        have w := g 0 (Fin.succ 0) (by simp)
        have t := ih (fun i => a i.succ) (fun j => v j.succ.succ) (by omega)
          (by
            intro i j e
            apply g
            simp only [Fin.val_succ]
            omega)
        rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,List.flatMap_cons,t]
        rw [← u,← w]
        rfl

theorem paired (q : Fin n) (T : Tape.TM n) :
    (listing q T).flatMap doubles = ROM.table q (Blocks.twin T) := by
  apply pairRows (instr q T) (ROM.entry q (Blocks.twin T)) (by omega)
  intro i j e
  unfold instr ROM.entry
  dsimp only [Blocks.twin]
  rw [spell]
  have r : (⟨i.val/2,by have := i.isLt; omega⟩ : Fin n) =
      (⟨j.val/4,by have := j.isLt; omega⟩ : Fin n) := Fin.ext (by dsimp; omega)
  rw [r,e]

theorem exactFile (q : Fin n) (T : Tape.TM n) :
    serialize (listing q T)=Fixed50.file q (Blocks.twin T) := by
  rw [serialize,paired,Fixed50.file,Cycle.image,List.append_nil]
theorem programLength (q : Fin n) (T : Tape.TM n) :
    (Fixed50.file q (Blocks.twin T)).length=4*n+4*mass (listing q T) := by
  rw [← exactFile,length]
  have r : (listing q T).length=2*n := List.length_ofFn
  rw [r]
  omega

#print axioms Fixed50.Source.primPayload
#print axioms Fixed50.Source.primBits
#print axioms Fixed50.Source.primDoubles
#print axioms Fixed50.Source.quoteEq
#print axioms Fixed50.Source.primPack
#print axioms Fixed50.Source.primFile
#print axioms Fixed50.Source.packLength
#print axioms Fixed50.Source.length
#print axioms Fixed50.Source.spell
#print axioms Fixed50.Source.pairRows
#print axioms Fixed50.Source.paired
#print axioms Fixed50.Source.exactFile
#print axioms Fixed50.Source.programLength
end Fixed50.Source
