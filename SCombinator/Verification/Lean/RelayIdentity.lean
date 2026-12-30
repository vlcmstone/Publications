import RelayTrailer

/- Injectivity of a two-choice ROM, including the number of states.
   A longer file consumes strictly more records and needs a weakly
   longer trailer. Equal bit strings therefore force the same arity. -/
namespace Relay.Identity
open Search (Bits pack file)
open ROM (Machine table record)
open Blocks (trailer)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {n m : Nat} {a b x y : Bits} {l r : List Bits}

theorem split (e : pack a ++ x = pack b ++ y) : a=b ∧ x=y := by
  induction a generalizing b with
  | nil => cases b <;> simp [pack] at e ⊢; assumption
  | cons h t ih =>
    cases b with
    | nil => simp [pack] at e
    | cons k z =>
      simp only [pack,List.cons_append,List.cons.injEq,true_and] at e
      exact ⟨congrArg₂ List.cons e.1 (ih e.2).1,(ih e.2).2⟩

theorem residual (e : file l ++ x = file r ++ y) (d : l.length<r.length) : y.length<x.length := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => simp at d
    | cons a r =>
      change x = file (a::r) ++ y at e
      rw [e,List.length_append,show file (a::r)=pack a ++ file r from List.flatMap_cons,
        List.length_append,Trailer.packSize]
      omega
  | cons a l ih =>
    cases r with
    | nil => simp at d
    | cons b r =>
      simp only [file,List.flatMap_cons,List.append_assoc] at e
      exact ih (r:=r) (split e).2 (by simpa using d)

theorem equal (e : file l ++ x = file r ++ y) (d : l.length=r.length) : l=r := by
  induction l generalizing r with
  | nil => cases r <;> simp_all
  | cons a l ih =>
    cases r with
    | nil => simp at d
    | cons b r =>
      simp only [file,List.flatMap_cons,List.append_assoc] at e
      obtain ⟨z,k⟩ := split e
      exact congrArg₂ List.cons z (ih k (by simpa using d))

def rom (p : Fin n) (M : Machine n) := Cycle.image p M (trailer p)
theorem noSmaller (p : Fin n) (M : Machine n) (q : Fin m) (N : Machine m)
    (e : rom p M = rom q N) : m≤n := by
  by_contra g
  have t := residual (l:=table p M) (r:=table q N) (x:=trailer p) (y:=trailer q) e
    (by simp only [table,List.length_ofFn]; omega)
  rw [Trailer.length,Trailer.length,Trailer.width,Trailer.width] at t
  have h := Trailer.mono (m-1) (n-1) (by omega)
  omega

theorem arity (p : Fin n) (M : Machine n) (q : Fin m) (N : Machine m)
    (e : rom p M = rom q N) : n=m :=
  Nat.le_antisymm (noSmaller q N p M e.symm) (noSmaller p M q N e)

theorem payload (p : Fin n) : Function.Injective (record p) := by
  rintro (_|⟨a,w,d⟩) (_|⟨b,w',d'⟩) e
  · rfl
  · cases e
  · cases e
  · simp only [record,List.cons.injEq] at e
    have r := congrArg (fun z : Bits => Search.val z.reverse) e.2.2
    simp only [List.reverse_reverse,ROM.value] at r
    have s := congrArg (ROM.rename p) (Fin.ext r : ROM.rename p a = ROM.rename p b)
    rw [ROM.swap,ROM.swap] at s
    rw [s,e.1,e.2.1]

theorem same (p : Fin n) (M : Machine n) (q : Fin n) (N : Machine n)
    (e : rom p M = rom q N) : p=q ∧ M=N := by
  have k := congrArg (Trailer.state n) e
  rw [rom,rom,Trailer.read,Trailer.read] at k
  have u := Fin.ext k
  subst q
  refine ⟨rfl,?_⟩
  have h := equal (l:=table p M) (r:=table p N) (x:=trailer p) (y:=trailer p) e
    (by simp [table])
  funext i s b
  apply payload p
  let z := ROM.index p s b i
  have j : z < (table p M).length := by simpa [table,z] using ROM.valid p s b i
  have g : z < (table p N).length := by simpa [table,z] using ROM.valid p s b i
  have a : (table p M)[z] = record p (M i s b) :=
    (List.getElem_ofFn (f:=ROM.entry p M) (i:=z) j).trans (ROM.read p s M b i)
  have c : (table p N)[z] = record p (N i s b) :=
    (List.getElem_ofFn (f:=ROM.entry p N) (i:=z) g).trans (ROM.read p s N b i)
  have a' : (table p N)[z] = record p (M i s b) := by simpa only [h] using a
  exact a'.symm.trans c

#print axioms Relay.Identity.split
#print axioms Relay.Identity.residual
#print axioms Relay.Identity.arity
#print axioms Relay.Identity.payload
#print axioms Relay.Identity.same
end Relay.Identity
