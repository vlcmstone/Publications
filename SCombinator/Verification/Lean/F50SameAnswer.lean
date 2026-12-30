import F50WordRoot
import F50TotalReader

/- A single chosen table, code and seed for each input. A statement
   about equality of answers at every date, not just of final graphs.
   No decoder is fed the answer or the state of another decoder. -/
namespace Fixed50.SameAnswer
open Bare Relay
open Nat.Partrec (Code)
open Fixed50.Index (frame interpreter applyCode)
open Fixed50.Result (tree)
open Fixed50.Observable (state bits read decodeBits Event)
open Fixed50.WordRoot (Program)
open LinearBridge (literal)
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

structure MatchAt (a : Tree) (r : Part Word) : Prop where
  live : Main.PhysicalLaw a
  agreement : ∀ i, read (state a i)=decodeBits (bits a i) ∧
                    read (state a i)=CellStream.decode (bits a i)
  early : Measured.answer a=r
  complete : TotalReader.answer a=r
  firstDate : ∀ y, y ∈ r ↔ ∃! j, RawTime.At a (literal y) j ∧ Event a y j

variable {n : Nat} {q : Fin n} {T : Tape.TM n} {f : Word →. Word}

theorem simultaneous (s : Program q T f) (x : Word) :
    MatchAt (tree (file q (Blocks.twin T)) x) (f x) := by
  let a := tree (file q (Blocks.twin T)) x
  have g : Observable.Computes a f x := s.decoded x
  have link (w : Word) : (∃ j, RawTime.At a w j) ↔
      ∃ y, y ∈ f x ∧ w=literal y :=
    (RawTime.source q (Blocks.twin T) (Standard.input x) (w:=w)).symm.trans (s.source x w)
  have both (i : Nat) : read (state a i)=CellStream.decode (bits a i) :=
    CellStream.allTables q (Blocks.twin T) (Standard.input x) i
  refine ⟨g.active,fun i => ⟨g.agreement i,both i⟩,s.measured x,?_,?_⟩
  · apply Part.ext
    intro y
    refine (TotalReader.graph a y).trans ((TotalReader.active a g.active y).trans ?_)
    refine Iff.trans ?_ (g.finiteState y).symm
    unfold CellStream.Sees
    apply exists_congr
    intro i
    rw [← Character.checked,Observable.online,← Observable.sealed]
    exact iff_of_eq (congrArg (fun v => v=some y) ((both i).symm.trans (g.agreement i)))
  · intro y
    constructor
    · intro d
      obtain ⟨j,h⟩ := (link (literal y)).mpr ⟨y,d,rfl⟩
      obtain ⟨k,v,_⟩ := g.success y d
      have e : j=k := (v.2.2.1 j).mp
        ((Observable.trajectory g.active j).2.2.2.2.2.mp ((h.once j).mpr rfl))
      subst k
      exact ⟨j,⟨h,v⟩,fun i t => (RawTime.exclusive t.1 h).1⟩
    · rintro ⟨j,⟨h,_⟩,_⟩
      obtain ⟨u,d,e⟩ := (link (literal y)).mp ⟨j,h⟩
      have t := congrArg Standard.out e
      rw [Standard.recoverWord,Standard.recoverWord] at t
      rw [t]
      exact d

theorem fixed :
    ∃ (n : Nat) (T : Tape.TM n) (q : Fin n),
      let p := file q (Blocks.twin T)
      Program q T interpreter ∧ Primrec₂ (fun c x => Syntax.code (tree p (frame c x))) ∧
      (∀ c x, MatchAt (tree p (frame c x)) (applyCode c x)) ∧
      ∀ f : Word →. Word, Partrec f ↔ ∃ c : Code, ∀ x, MatchAt (tree p (frame c x)) (f x) := by
  obtain ⟨_,_,n,T,q,s,g,_⟩ := WordRoot.fixed
  let p := file q (Blocks.twin T)
  refine ⟨n,T,q,s,g,?_,?_⟩
  · intro c x
    rw [← Index.evalAt]
    exact simultaneous s (frame c x)
  · intro f
    constructor
    · intro h
      obtain ⟨c,e⟩ := (Index.allPrograms f).mp h
      refine ⟨c,fun x => ?_⟩
      rw [← e x]
      exact simultaneous s (frame c x)
    · rintro ⟨c,h⟩
      apply WordRoot.reverse (p:=p) (c:=c)
      intro x y
      rw [← (h x).early]
      exact Measured.graph _ _

end

#print axioms Fixed50.SameAnswer.simultaneous
#print axioms Fixed50.SameAnswer.fixed
end Fixed50.SameAnswer
