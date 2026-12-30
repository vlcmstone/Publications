import ArticleInsert

/- A producer is used as a parameter of the compiler, never as its input.
   The compiler makes only primitive recursive transformations of lists.
   A missing instruction is represented by ([],0). -/
namespace ArticleAssemble
open Fixed50 Relay ArticleProducer ArticleInsert
open Nat.Partrec (Code)
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
noncomputable section
variable {n : Nat}

abbrev Line := Word × Nat
abbrev Listing := List Line

def describe : Option (Action n) → Line
  | none => ([],0)
  | some a => ([true,a.write,a.right,a.emit.isSome,a.emit.getD false],a.dest.val)

def render (e : Line) := e.1 ++ List.replicate e.2 true ++ [false]
def emit (v : Listing) := v.flatMap render ++ [true]
def both (P : Program n) (i : Fin (n+1)) :=
  [describe (P i false),describe (P i true)]
def listing (P : Program n) : Listing := (List.finRange (n+1)).flatMap (both P)

theorem exactCode (P : Program n) : emit (listing P) = code P := by
  have one (a : Option (Action n)) : render (describe a)=record a := by
    cases a <;> rfl
  unfold emit listing ArticleProducer.code
  rw [List.flatMap_assoc]
  simp [both,one]

def offset (x : Line) : Line := if x.1=[] then x else (x.1,x.2+11)
def lead (b : Bool) : Listing :=
  (List.finRange 11).flatMap fun i =>
    [describe (some (row (n:=0) b i.val false)), describe (some (row (n:=0) b i.val true))]
def first (i : Fin 11) : Fin (n+11+1) := ⟨i.val,by omega⟩

theorem states (n : Nat) :
    List.finRange (n+11+1) =
      (List.finRange 11).map first ++ (List.finRange (n+1)).map old := by
  apply List.ext_getElem
  · simp;omega
  intro i hi hj
  by_cases a : i < 11
  · rw [List.getElem_append_left (by simpa using a)]
    simp [first]
  · rw [List.getElem_append_right (by simp;omega)]
    apply Fin.ext
    simp [old]
    omega

theorem offsetAt (a : Option (Action n)) :
    describe (a.map shift)=offset (describe a) := by
  cases a <;> rfl

theorem add (P : Program n) (b : Bool) :
    listing (attach b P)=lead b ++ (listing P).map offset := by
  unfold listing lead
  rw [states,List.flatMap_append,List.flatMap_map,List.flatMap_map,List.map_flatMap]
  congr 1
  congr 1
  funext i
  simp [both,older,offsetAt]

def stack (b : Bool) (v : Listing) : Listing := lead b ++ v.map offset
def appendTo (P : Program n) (u : Word) : Listing := u.foldr stack (listing P)
def compile (P : Program n) (c : Code) :=
  emit (appendTo P (Index.frame c []).reverse)

theorem run (P : Program n) (u : Word) :
    ∃ k, ∃ Q : Program k, listing Q=appendTo P u ∧
        ∀ x y, Returns Q (initial k x) y ↔ Returns P (initial n (u.reverse++x)) y := by
  induction u with
  | nil => exact ⟨n,P,rfl,fun _ _ => Iff.rfl⟩
  | cons b u ih =>
    obtain ⟨k,Q,h,r⟩ := ih
    refine ⟨k+11,attach b Q,?_,?_⟩
    · rw [add,h];rfl
    · intro x y
      rw [ArticleInsert.insert,r,List.reverse_cons,List.append_assoc];rfl

theorem transfer (P : Program n) (c : Code) :
    Legal (compile P c) ∧ ∀ x y, Halts (compile P c) x y ↔
      Returns P (initial n (Index.frame c x)) y := by
  obtain ⟨k,Q,h,r⟩ := run P (Index.frame c []).reverse
  have eq : code Q = compile P c := (exactCode Q).symm.trans (congrArg emit h)
  refine ⟨⟨k,Q,eq⟩,?_⟩
  intro x y
  have same : (Index.frame c []).reverse.reverse ++ x = Index.frame c x := by
    simp [Index.frame,Index.put,List.append_assoc]
  have s := r x y
  rw [same] at s
  constructor
  · rintro ⟨j,R,t,v⟩
    obtain ⟨e,g⟩ := ArticleSyntax.unambiguous (t.trans eq.symm)
    subst j
    cases eq_of_heq g
    exact s.mp v
  · exact fun a => ⟨k,Q,eq,s.mpr a⟩

theorem emitPrim : Primrec emit := by
  have unary : Primrec (fun n : Nat => List.replicate n true) := by
    refine (Primrec.list_map (g:=fun (_ _ : Nat) => true) Primrec.list_range
      (Primrec.const true).to₂).of_eq ?_
    intro z; rw [List.map_const',List.length_range]
  have line : Primrec render :=
    Primrec.list_append.comp (Primrec.list_append.comp .fst (unary.comp .snd)) (.const [false])
  exact Primrec.list_append.comp (Primrec.list_flatMap (g:=fun (_ : Listing) t => render t)
    .id (line.comp Primrec.snd).to₂) (.const [true])

theorem compiledPrim (P : Program n) : Primrec (compile P) := by
  have rise : Primrec offset :=
    Primrec.ite (Primrec.eq.comp .fst (.const [])) Primrec.id
      (Primrec.fst.pair (Primrec.nat_add.comp .snd (.const 11)))
  have addStep : Primrec₂ stack := by
    have head : Primrec lead :=
      (Primrec.cond Primrec.id (.const (lead true)) (.const (lead false))).of_eq
        (by intro b; cases b <;> rfl)
    exact (Primrec.list_append.comp (head.comp .fst)
      (Primrec.list_map (g:=fun (_ : Bool × Listing) u => offset u) Primrec.snd
        (rise.comp Primrec.snd).to₂)).to₂
  have go : Primrec (appendTo P) := Primrec.list_foldr
    (h:=fun (_ : Word) a => stack a.1 a.2) .id (.const (listing P))
    (addStep.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂
  exact emitPrim.comp (go.comp (Primrec.list_reverse.comp (Index.framePrim.comp .id (.const []))))

def Standard (P : Program n) : Prop :=
  ∀ x y, Returns P (initial n x) y ↔ y ∈ Index.interpreter x

theorem compiler (P : Program n) (ok : Standard P) :
    ArticleGraph.Works (compile P) ∧ Primrec (compile P) := by
  refine ⟨?_,compiledPrim P⟩
  intro c
  obtain ⟨a,r⟩ := transfer P c
  refine ⟨a,?_⟩
  intro x y
  rw [r,ok (Index.frame c x) y,Index.evalAt]

end
end ArticleAssemble
#print axioms ArticleAssemble.exactCode
#print axioms ArticleAssemble.add
#print axioms ArticleAssemble.transfer
#print axioms ArticleAssemble.compiledPrim
#print axioms ArticleAssemble.compiler
