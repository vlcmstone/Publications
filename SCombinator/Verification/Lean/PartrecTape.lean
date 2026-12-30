import PartrecStart
import RouteStop
namespace StandardBridge
open Turing Turing.ToPartrec Turing.PartrecToTM2
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000
noncomputable section

local instance four : Fintype K' :=
  ⟨{.main,.rev,.aux,.stack},by intro k; cases k <;> simp⟩
abbrev Cell := TM2to1.Γ' K' Alphabet
abbrev Label := TM2to1.Λ' K' Alphabet Λ' Store
def tapeProgram : Label → TM1.Stmt Cell Label Store := TM2to1.tr program
def initial (x : ℕ) : List Cell := TM2to1.trInit K'.main (Γ:=Alphabet) (numeral x)
def tapeEval (c : Code) (x : ℕ) :=
  letI : Inhabited Λ' := first c
  TM1.eval tapeProgram (initial x)
def reads (t : ListBlank Cell) (y : ℕ) :=
  ∀ i, (t.nth i).2 K'.main = (numeral y).reverse[i]?
theorem readUnique {t : ListBlank Cell} {x y : ℕ} (a : reads t x) (b : reads t y) : x=y := by
  have e : (numeral x).reverse=(numeral y).reverse :=
    List.ext_getElem? (fun i => (a i).symm.trans (b i))
  exact unique (by simpa using congrArg List.reverse e)

variable {c : Code} {x y : ℕ} {f : ℕ →. ℕ} {t : ListBlank Cell}
theorem domTape (c : Code) (x : ℕ) : (tapeEval c x).Dom ↔ (eval2 c x).Dom := by
  let : Inhabited Λ' := first c
  exact TM2to1.tr_eval_dom program K'.main (numeral x)
theorem seen (u : t ∈ tapeEval c x) (v : numeral y ∈ eval2 c x) : reads t y := by
  let : Inhabited Λ' := first c
  obtain ⟨st,w,h,d,m⟩ := TM2to1.tr_eval program K'.main (numeral x) u v
  intro i
  rw [← h,TM2to1.addBottom_nth_snd,← m]
  exact TM2to1.stk_nth_val i (d K'.main)

theorem graph1 (g : Codes f c) :
    y ∈ f x ↔ ∃ t, t ∈ tapeEval c x ∧ reads t y := by
  constructor
  · intro h
    have v : numeral y ∈ eval2 c x := by rw [standard g]; exact Part.mem_map _ h
    have a := (domTape c x).mpr (Part.dom_iff_mem.mpr ⟨_,v⟩)
    exact ⟨_,Part.get_mem a,seen (Part.get_mem a) v⟩
  · rintro ⟨t,u,r⟩
    have e := (domTape c x).mp (Part.dom_iff_mem.mpr ⟨_,u⟩)
    obtain ⟨z,k⟩ := Part.dom_iff_mem.mp e
    rw [standard g] at k
    obtain ⟨a,h,rfl⟩ := (Part.mem_map_iff _).mp k
    have b : numeral a ∈ eval2 c x := by rw [standard g]; exact Part.mem_map _ h
    exact readUnique (seen u b) r ▸ h

/-- 13 binary cells per symbol, including the bottom mark and four tracks. -/
def triple : Option Γ' → Bool × Bool × Bool
 | none => (false,false,false)
 | some .consₗ => (true,false,false)
 | some .cons => (true,false,true)
 | some .bit0 => (true,true,false)
 | some .bit1 => (true,true,true)
def un (a b d : Bool) : Option Γ' :=
  if a then some (if b then (if d then .bit1 else .bit0) else
                   (if d then .cons else .consₗ)) else none
theorem trip (x : Option Γ') : un (triple x).1 (triple x).2.1 (triple x).2.2 = x := by
  cases x with
  | none => rfl
  | some a => cases a <;> rfl
def word (c : Cell) : List.Vector Bool 13 :=
  ⟨[c.1,
    (triple (c.2 .main)).1,(triple (c.2 .main)).2.1,(triple (c.2 .main)).2.2,
    (triple (c.2 .rev)).1,(triple (c.2 .rev)).2.1,(triple (c.2 .rev)).2.2,
    (triple (c.2 .aux)).1,(triple (c.2 .aux)).2.1,(triple (c.2 .aux)).2.2,
    (triple (c.2 .stack)).1,(triple (c.2 .stack)).2.1,(triple (c.2 .stack)).2.2],rfl⟩
def unpack (v : List.Vector Bool 13) : Cell :=
  (v.get ⟨0,by decide⟩,fun k => match k with
    | .main => un (v.get ⟨1,by decide⟩) (v.get ⟨2,by decide⟩) (v.get ⟨3,by decide⟩)
    | .rev => un (v.get ⟨4,by decide⟩) (v.get ⟨5,by decide⟩) (v.get ⟨6,by decide⟩)
    | .aux => un (v.get ⟨7,by decide⟩) (v.get ⟨8,by decide⟩) (v.get ⟨9,by decide⟩)
    | .stack => un (v.get ⟨10,by decide⟩) (v.get ⟨11,by decide⟩) (v.get ⟨12,by decide⟩))
theorem blank : word default = List.Vector.replicate 13 false := rfl
theorem inverse (c : Cell) : unpack (word c) = c := by
  apply Prod.ext
  · rfl
  · funext k
    cases k <;> exact trip _

def pack (t : ListBlank Cell) := t.flatMap (fun x => (word x).toList) ⟨13,rfl⟩
def binary (v : List Cell) := v.flatMap (fun x => (word x).toList)
def firstSymbol (w : ListBlank Bool) : Cell :=
  unpack ⟨[w.nth 0,w.nth 1,w.nth 2,w.nth 3,w.nth 4,w.nth 5,w.nth 6,w.nth 7,w.nth 8,w.nth 9,w.nth 10,w.nth 11,w.nth 12],rfl⟩
theorem firstPack (t : ListBlank Cell) : firstSymbol (pack t) = t.head := by
  refine t.induction_on ?_
  intro l
  cases l with
  | nil => exact inverse default
  | cons a r => exact inverse a
theorem restPack (t : ListBlank Cell) :
    (ListBlank.tail)^[13] (pack t) = pack t.tail := by
  refine t.induction_on ?_
  intro l
  cases l <;> rfl
theorem faithful : Function.Injective pack := by
  intro t w e
  apply ListBlank.ext
  intro n
  induction n generalizing t w with
  | zero => rw [ListBlank.nth_zero,ListBlank.nth_zero,← firstPack,← firstPack w,e]
  | succ n ih =>
    rw [ListBlank.nth_succ,ListBlank.nth_succ]
    exact ih ((restPack t).symm.trans ((congrArg (ListBlank.tail^[13]) e).trans (restPack w)))

abbrev BinaryLabel := TM1to1.Λ' Cell Label Store
def bitProgram : BinaryLabel → TM1.Stmt Bool BinaryLabel Store :=
  TM1to1.tr word unpack tapeProgram
def blockConfig := TM1to1.trCfg (Λ:=Label) (σ:=Store) word blank
theorem initBits (c : Code) (v : List Cell) :
    letI : Inhabited Λ' := first c
    blockConfig (TM1.init v) = TM1.init (binary v) := by
  simp only [blockConfig,TM1.init,TM1to1.trCfg,Tape.mk₁,Tape.mk₂,TM1to1.trTape_mk']
  rfl
theorem binaryStep :
    StateTransition.Respects (TM1.step tapeProgram) (TM1.step bitProgram)
      (fun a b => blockConfig a = b) :=
  TM1to1.tr_respects (enc:=word) (dec:=unpack) (enc0:=blank) (M:=tapeProgram) inverse
theorem outputBits (v : TM1.Cfg Cell Label Store) :
    (blockConfig v).Tape.right₀ = pack v.Tape.right₀ := by
  cases v
  simp only [blockConfig,TM1to1.trCfg,TM1to1.trTape,TM1to1.trTape',Tape.mk'_right₀]
  rfl
def eval0 (c : Code) (x : ℕ) :=
  letI : Inhabited Λ' := first c
  TM0.eval (TM1to0.tr bitProgram) (binary (initial x))
theorem reduction (c : Code) (x : ℕ) :
    eval0 c x = Part.map pack (tapeEval c x) := by
  let : Inhabited Λ' := first c
  unfold eval0 tapeEval
  rw [TM1to0.tr_eval,TM1.eval,TM1.eval,← initBits c (initial x),
      StateTransition.tr_eval' _ _ _ binaryStep, Part.map_eq_map,Part.map_map,Part.map_map]
  exact congrArg (fun h => Part.map h _) (funext outputBits)
theorem finite0 (c : Code) :
    letI : Inhabited Λ' := first c
    ∃ support : Finset (TM1to0.Λ' bitProgram), TM0.Supports (TM1to0.tr bitProgram) ↑support := by
  let : Inhabited Λ' := first c
  have t := TM2to1.tr_supports program (finite2 c)
  have b := TM1to1.tr_supports word unpack tapeProgram t
  exact ⟨_,TM1to0.tr_supports bitProgram b⟩
theorem graph0 (g : Codes f c) :
    y ∈ f x ↔ ∃ t, pack t ∈ eval0 c x ∧ reads t y := by
  rw [reduction,graph1 g]
  constructor
  · rintro ⟨w,h,d⟩
    exact ⟨w,Part.mem_map _ h,d⟩
  · rintro ⟨w,h,d⟩
    obtain ⟨v,k,e⟩ := (Part.mem_map_iff _).mp h
    exact ⟨v,k,faithful e ▸ d⟩
theorem binaryGraph (h : Partrec f) :
    ∃ c, Codes f c ∧ ∀ x, ((eval0 c x).Dom ↔ (f x).Dom) ∧
       ∀ y, y ∈ f x ↔ ∃ t, pack t ∈ eval0 c x ∧ reads t y := by
  obtain ⟨c,g⟩ := realize h
  refine ⟨c,g,fun x => ⟨?_,fun _ => graph0 g⟩⟩
  rw [reduction]
  change (tapeEval c x).Dom ↔ _
  rw [domTape,standard g]
  exact Iff.rfl
/-- Equal four stacks give exactly the same inclusive right tape. -/
theorem whole {u v : Option Λ'} {i j : Store} {S : ∀ k, List (Alphabet k)}
    {a b : TM1.Cfg Cell Label Store}
    (h : TM2to1.TrCfg (TM2.Cfg.mk u i S) a)
    (g : TM2to1.TrCfg (TM2.Cfg.mk v j S) b) : a.Tape.right₀=b.Tape.right₀ := by
  cases h with
  | mk l d =>
    cases g with
    | mk r e =>
      have z : l=r := by
        apply ListBlank.ext
        intro n
        funext k
        exact (TM2to1.stk_nth_val n (d k)).trans (TM2to1.stk_nth_val n (e k)).symm
      subst r; rfl

theorem exactTape (g : Codes f c) (h : y ∈ f x) :
    ListBlank.mk (initial y) ∈ tapeEval c x := by
  let : Inhabited Λ' := first c
  have v : PartrecToTM2.halt [y] ∈ StateTransition.eval (TM2.step program)
      (TM2.init K'.main (numeral x)) := by
    have a : (TM2.init K'.main (numeral x) : TM2.Cfg Alphabet Λ' Store) =
        PartrecToTM2.init c [x] := correctInit c x
    have b : StateTransition.eval (TM2.step program) (PartrecToTM2.init c [x]) =
        Part.map PartrecToTM2.halt (c.eval [x]) := tr_eval c [x]
    rw [a,b,g]
    exact Part.mem_map _ (Part.mem_map _ h)
  have initRel (n : ℕ) : TM2to1.TrCfg
      (TM2.init K'.main (numeral n) : TM2.Cfg Alphabet Λ' Store)
      (TM1.init (initial n) : TM1.Cfg Cell Label Store) := TM2to1.trCfg_init _ _
  obtain ⟨u,b,k⟩ := StateTransition.tr_eval (TM2to1.tr_respects program) (initRel x) v
  have d := initRel y
  have a : (TM2.init K'.main (numeral y) : TM2.Cfg Alphabet Λ' Store) =
      PartrecToTM2.init c [y] := correctInit c y
  rw [a] at d
  unfold PartrecToTM2.halt at b
  unfold PartrecToTM2.init at d
  have z := whole b d
  simp only [TM1.init,Turing.Tape.mk₁,Turing.Tape.mk₂,Turing.Tape.mk'_right₀] at z
  exact (Part.mem_map_iff _).mpr ⟨u,k,z⟩

def tags (w : List Bool) := w.flatMap (fun b => [true,b])
theorem tagLength (l : List Bool) : (tags l).length=2*l.length := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    change (true::a::tags r).length=_
    rw [List.length_cons,List.length_cons,ih,List.length_cons]; omega
local instance cellEq : DecidableEq Cell := fun a b =>
  if h : word a = word b then isTrue ((inverse a).symm.trans ((congrArg unpack h).trans (inverse b)))
  else isFalse (fun e => h (congrArg word e))
def doubled (a : Cell) : List.Vector Bool 26 :=
  ⟨tags (word a).toList,by rw [tagLength]; rfl⟩
def marked (a : Cell) : List.Vector Bool 26 :=
  if a=default then List.Vector.replicate 26 false else doubled a
def unmark (w : List.Vector Bool 26) : Cell :=
  unpack ⟨[w.get ⟨1,by decide⟩,w.get ⟨3,by decide⟩,w.get ⟨5,by decide⟩,w.get ⟨7,by decide⟩,w.get ⟨9,by decide⟩,w.get ⟨11,by decide⟩,w.get ⟨13,by decide⟩,w.get ⟨15,by decide⟩,w.get ⟨17,by decide⟩,w.get ⟨19,by decide⟩,w.get ⟨21,by decide⟩,w.get ⟨23,by decide⟩,w.get ⟨25,by decide⟩],rfl⟩
theorem mb : marked default = List.Vector.replicate 26 false := by simp [marked]
theorem mu (a : Cell) : unmark (marked a) = a := by
  by_cases e : a=default
  · subst a; rw [mb]; exact inverse default
  · rw [marked,ite_eq_right e]; exact inverse a
def put (v : List Cell) := v.flatMap (fun a => (marked a).toList)
theorem present (n : ℕ) (a : Cell) (h : a ∈ initial n) : a ≠ default := by
  unfold initial TM2to1.trInit at h
  dsimp only at h
  rcases List.mem_cons.mp h with e|e
  · rw [e]; intro g; exact Bool.noConfusion (congrArg Prod.fst g)
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp (List.mem_of_mem_tail e)
    intro k
    have d := congrArg (fun a : Cell => a.2 K'.main) k
    change Function.update (fun _ : K' => (none : Option Γ')) K'.main (some v) K'.main = none at d
    rw [Function.update_self] at d
    contradiction
def io (n : ℕ) := binary (initial n)
theorem framing (n : ℕ) : put (initial n) = tags (io n) := by
  suffices ∀ l : List Cell, (∀ a ∈ l, a≠default) → put l = tags (binary l) from
    this _ (present n)
  intro l
  induction l with
  | nil => intro; rfl
  | cons a l ih =>
    intro h
    have b := h a (by simp)
    have d := ih (fun x e => h x (by simp [e]))
    change (marked a).toList ++ put l = tags ((word a).toList ++ binary l)
    rw [d,marked,ite_eq_right b]
    change tags (word a).toList ++ tags (binary l) = tags ((word a).toList ++ binary l)
    unfold tags
    rw [List.flatMap_append]

def mpack (t : ListBlank Cell) := t.flatMap (fun x => (marked x).toList) ⟨26,by rw [mb];rfl⟩
def markedProgram : BinaryLabel → TM1.Stmt Bool BinaryLabel Store :=
  TM1to1.tr marked unmark tapeProgram
def config := TM1to1.trCfg (Λ:=Label) (σ:=Store) marked mb
theorem initMark (c : Code) (v : List Cell) :
    letI : Inhabited Λ' := first c
    config (TM1.init v) = TM1.init (put v) := by
  simp only [config,TM1.init,TM1to1.trCfg,Turing.Tape.mk₁,Turing.Tape.mk₂,TM1to1.trTape_mk']
  rfl
theorem markStep :
    StateTransition.Respects (TM1.step tapeProgram) (TM1.step markedProgram)
      (fun a b => config a = b) :=
  TM1to1.tr_respects (enc:=marked) (dec:=unmark) (enc0:=mb) (M:=tapeProgram) mu
theorem outMark (v : TM1.Cfg Cell Label Store) :
    (config v).Tape.right₀ = mpack v.Tape.right₀ := by
  cases v
  simp only [config,TM1to1.trCfg,TM1to1.trTape,TM1to1.trTape',Turing.Tape.mk'_right₀]
  rfl
def evalM (c : Code) (x : ℕ) :=
  letI : Inhabited Λ' := first c
  TM0.eval (TM1to0.tr markedProgram) (put (initial x))
theorem reduceM (c : Code) (x : ℕ) :
    evalM c x = Part.map mpack (tapeEval c x) := by
  let : Inhabited Λ' := first c
  unfold evalM tapeEval
  rw [TM1to0.tr_eval,TM1.eval,TM1.eval,← initMark c (initial x),
      StateTransition.tr_eval' _ _ _ markStep, Part.map_eq_map,Part.map_map,Part.map_map]
  exact congrArg (fun h => Part.map h _) (funext outMark)
theorem finiteM (c : Code) :
    letI : Inhabited Λ' := first c
    ∃ support : Finset (TM1to0.Λ' markedProgram), TM0.Supports (TM1to0.tr markedProgram) ↑support := by
  let : Inhabited Λ' := first c
  have t := TM2to1.tr_supports program (finite2 c)
  have b := TM1to1.tr_supports marked unmark tapeProgram t
  exact ⟨_,TM1to0.tr_supports markedProgram b⟩
theorem index (x y : ℕ) (e : io x=io y) : x=y := by
  have a (v : ℕ) : reads (ListBlank.mk (initial v)) v := by
    have h : TM2to1.TrCfg
       (TM2.init K'.main (numeral v) : TM2.Cfg Alphabet Λ' Store)
       (TM1.init (initial v) : TM1.Cfg Cell Label Store) := TM2to1.trCfg_init _ _
    have general {p : Option Λ'} {b : Store} {s : ∀ k, List (Alphabet k)}
        {z : TM1.Cfg Cell Label Store} (r : TM2to1.TrCfg ⟨p,b,s⟩ z) (n : ℕ) :
        (z.Tape.right₀.nth n).2 K'.main=(s K'.main).reverse[n]? := by
      cases r with
      | mk l d =>
        rw [Turing.Tape.mk'_right₀, TM2to1.addBottom_nth_snd]
        exact TM2to1.stk_nth_val n (d _)
    intro n
    unfold TM2.init TM1.init at h
    have z := general h n
    simp only [Turing.Tape.mk₁,Turing.Tape.mk₂,Turing.Tape.mk'_right₀,Function.update_self] at z
    exact z
  have b : pack (ListBlank.mk (initial x))=pack (ListBlank.mk (initial y)) :=
    congrArg ListBlank.mk e
  exact readUnique (a x) (by rw [faithful b]; exact a y)
#print axioms exactTape
#print axioms finiteM
#print axioms reduceM
#print axioms index
namespace Adapter
open PostBridge
abbrev Side := ListBlank Bool
def seq (l : Side) : PostBridge.Stream := l.nth
theorem head (l : Side) : seq l 0=l.head := ListBlank.nth_zero l
theorem tail (l : Side) : rest (seq l) = seq l.tail := funext (ListBlank.nth_succ l)
theorem cons (l : Side) (b : Bool) : seq (l.cons b)=more b (seq l) := by
  funext n
  cases n with
  | zero => rw [head,ListBlank.head_cons]; rfl
  | succ n => exact (ListBlank.nth_succ _ _).trans (congrArg (fun v => seq v n) (ListBlank.tail_cons b l))
theorem empty : seq (ListBlank.mk [])=(fun _ => false) := by
  funext i
  simp [seq,List.getI_eq_getElem?_getD]
theorem feedTags (w : List Bool) :
    seq (ListBlank.mk (tags w)) = feed (ReadoutH.frame w) := by
  induction w with
  | nil =>
    change seq (ListBlank.mk []) = _
    rw [empty];funext i;cases i <;> rfl
  | cons b w ih =>
    change seq (((ListBlank.mk (tags w)).cons b).cons true) = _
    rw [cons,cons,ih]
    rfl
theorem frameRead (w z : List Bool) :
    PostBridge.reads (seq (ListBlank.mk (tags w))) z ↔ w=z := by
  rw [feedTags,reading]
  have e := LogProof.framed w []
  rw [List.append_nil] at e
  rw [e]

variable {L : Type} [Inhabited L] {M : TM0.Machine Bool L} {n : ℕ}
structure Numbering (M : TM0.Machine Bool L) (n : ℕ) where
  live : Set L
  stable : TM0.Supports M live
  num : L → Fin n
  label : Fin n → L
  back : ∀ q ∈ live, label (num q)=q

theorem finite {S : Finset L} (h : TM0.Supports M ↑S) :
    ∃ n, Nonempty (Numbering M n) := by
  classical
  let e := Fintype.equivFin (↑S : Type)
  let a : (↑S : Type) := ⟨default,h.1⟩
  let f (q : L) := e (if b : q ∈ S then ⟨q,b⟩ else a)
  refine ⟨_,⟨⟨↑S,h,f,fun i => (e.symm i).val,?_⟩⟩⟩
  intro q b
  change q ∈ S at b
  simp [f,b]

def act : TM0.Stmt Bool → Act
 | .move .right => .move true
 | .move .left => .move false
 | .write b => .write b
def inv : Act → TM0.Stmt Bool
 | .move true => .move .right
 | .move false => .move .left
 | .write b => .write b
theorem restore (a : TM0.Stmt Bool) : inv (act a)=a := by
  cases a with
  | write => rfl
  | move d => cases d <;> rfl

variable (d : Numbering M n)
def table : P n := fun i b =>
  (M (d.label i) b).map (fun p => (d.num p.1,act p.2))
theorem lookup {q : L} {a : Bool} (k : q ∈ d.live) :
    table d (d.num q) a=(M q a).map (fun p => (d.num p.1,act p.2)) := by
  rw [table,d.back q k]
theorem invert {q : L} {a : Bool} {p : Fin n} {o : Act} (k : q ∈ d.live)
    (e : table d (d.num q) a=some (p,o)) :
    ∃ r, r ∈ d.live ∧ M q a=some (r,inv o) ∧ d.num r=p := by
  rw [lookup d k] at e
  cases h : M q a with
  | none => rw [h] at e; contradiction
  | some z =>
    obtain ⟨r,j⟩ := z
    rw [h] at e
    change some (d.num r,act j) = some (p,o) at e
    cases e
    exact ⟨r,d.stable.2 h k,by rw [restore],rfl⟩

def Finish (M : TM0.Machine Bool L) (w : List Bool) (c : TM0.Cfg Bool L) :=
  ∃ b, b ∈ StateTransition.eval (TM0.step M) c ∧ PostBridge.reads (seq b.Tape.right₀) w
theorem backStep {w : List Bool} {c v : TM0.Cfg Bool L}
    (e : TM0.step M c=some v) (g : Finish M w v) : Finish M w c := by
  have eq := StateTransition.reaches_eval (f:=TM0.step M) (a:=c) (b:=v)
     (Relation.ReflTransGen.single e)
  unfold Finish
  rw [eq]
  exact g

theorem backward {p : Fin n} {a : Bool} {u v : PostBridge.Stream} {w : List Bool}
    (e : Eval (table d) w p a u v) :
    ∀ q l r, q ∈ d.live → d.num q=p → seq l=u → seq r=v →
      Finish M w ⟨q,⟨a,l,r⟩⟩ := by
  induction e with
  | @halt p a u v h out =>
    intro q l r k ep el er
    subst p u v
    rw [lookup d k] at h
    have z : M q a=none := by
      cases g : M q a with
      | none => rfl
      | some => rw [g] at h; contradiction
    refine ⟨_,StateTransition.mem_eval.mpr ⟨.refl,?_⟩,?_⟩
    · simp [TM0.step,z]
    · change PostBridge.reads (seq (r.cons a)) w
      rw [cons];exact out
  | @put p a u v j b h _ ih =>
    intro q l r k ep el er
    subst p u v
    obtain ⟨s,t,z,f⟩ := invert d k h
    exact backStep (by simp [TM0.step,z,inv,Turing.Tape.write]) (ih s l r t f rfl rfl)
  | @right p a u v j h _ ih =>
    intro q l r k ep el er
    subst p u v
    obtain ⟨s,t,z,f⟩ := invert d k h
    exact backStep (by simp [TM0.step,z,inv,Turing.Tape.move,head])
      (ih s (l.cons a) r.tail t f (cons l a) (tail r).symm)
  | @left p a u v j h _ ih =>
    intro q l r k ep el er
    subst p u v
    obtain ⟨s,t,z,f⟩ := invert d k h
    exact backStep (by simp [TM0.step,z,inv,Turing.Tape.move,head])
      (ih s l.tail (r.cons a) t f (tail l).symm (cons r a))

theorem forward {c : TM0.Cfg Bool L} {w : List Bool} (g : Finish M w c) :
    c.q ∈ d.live →
    Eval (table d) w (d.num c.q) c.Tape.head (seq c.Tape.left) (seq c.Tape.right) := by
  obtain ⟨b,h,out⟩ := g
  refine StateTransition.evalInduction (C:=fun t => t.q ∈ d.live →
    Eval (table d) w (d.num t.q) t.Tape.head (seq t.Tape.left) (seq t.Tape.right)) h ?_
  rintro ⟨q,⟨a,l,r⟩⟩ last ih k
  change q ∈ d.live at k
  change Eval _ _ (d.num q) a (seq l) (seq r)
  cases z : M q a with
  | none =>
    have e : TM0.step M ⟨q,⟨a,l,r⟩⟩ = none := by simp [TM0.step,z]
    have eq := Part.mem_unique last (StateTransition.mem_eval.mpr ⟨.refl,e⟩)
    rw [eq] at out
    change PostBridge.reads (seq (r.cons a)) w at out
    rw [cons] at out
    exact .halt (by rw [lookup d k,z];rfl) out
  | some pair =>
    obtain ⟨s,o⟩ := pair
    have ks := d.stable.2 z k
    have go : table d (d.num q) a=some (d.num s,act o) := by rw [lookup d k,z];rfl
    cases o with
    | write j =>
      apply PostBridge.Eval.put go
      exact ih ⟨s,⟨j,l,r⟩⟩ (by simp [TM0.step,z,Turing.Tape.write]) ks
    | move dir =>
      cases dir with
      | right =>
        apply PostBridge.Eval.right go
        rw [head,← cons,tail]
        exact ih ⟨s,⟨r.head,l.cons a,r.tail⟩⟩ (by simp [TM0.step,z,Turing.Tape.move]) ks
      | left =>
        apply PostBridge.Eval.left go
        rw [head,← cons,tail]
        exact ih ⟨s,⟨l.head,l.tail,r.cons a⟩⟩ (by simp [TM0.step,z,Turing.Tape.move]) ks

theorem graph (x w : List Bool) :
    Graph (table d) (d.num default) x w ↔
      ∃ v, v ∈ TM0.eval M (tags x) ∧ PostBridge.reads (seq v) w := by
  have main : Graph (table d) (d.num default) x w ↔ Finish M w (TM0.init (tags x)) := by
    unfold Graph
    dsimp only
    rw [← feedTags,head,tail,← empty]
    constructor
    · intro h
      exact backward d h default _ _ d.stable.1 rfl rfl rfl
    · intro h
      exact forward d h d.stable.1
  rw [main]
  constructor
  · rintro ⟨b,h,g⟩
    exact ⟨_,Part.mem_map _ h,g⟩
  · rintro ⟨v,h,g⟩
    obtain ⟨b,z,rfl⟩ := (Part.mem_map_iff _).mp h
    exact ⟨b,z,g⟩
end Adapter

def Represents (f : ℕ →. ℕ) (n : ℕ) (p : Fin n) (T : PostBridge.P n) :=
  ∀ x w, PostBridge.Graph T p (io x) w ↔ ∃ y, y ∈ f x ∧ w=io y

theorem post (h : Partrec f) : ∃ n p T, Represents f n p T := by
  obtain ⟨c,g⟩ := realize h
  let : Inhabited Λ' := first c
  obtain ⟨support,m⟩ := finiteM c
  obtain ⟨n,⟨d⟩⟩ := Adapter.finite m
  refine ⟨n,d.num default,Adapter.table d,?_⟩
  intro x w
  rw [Adapter.graph,← framing]
  change (∃ v, v ∈ evalM c x ∧ PostBridge.reads (Adapter.seq v) w) ↔ _
  rw [reduceM]
  constructor
  · rintro ⟨v,k,r⟩
    obtain ⟨t,z,rfl⟩ := (Part.mem_map_iff _).mp k
    have e := (domTape c x).mp (Part.dom_iff_mem.mpr ⟨_,z⟩)
    rw [standard g] at e
    have fdom : (f x).Dom := e
    have a := Part.get_mem fdom
    have u := Part.mem_unique z (exactTape g a)
    subst t
    change PostBridge.reads (Adapter.seq (ListBlank.mk (put (initial _)))) w at r
    rw [framing,Adapter.frameRead] at r
    exact ⟨_,a,r.symm⟩
  · rintro ⟨y,a,rfl⟩
    refine ⟨_,Part.mem_map _ (exactTape g a),?_⟩
    change PostBridge.reads (Adapter.seq (ListBlank.mk (put (initial y)))) (io y)
    rw [framing,Adapter.frameRead]

def seed {n : ℕ} (T : PostBridge.P n) (p : Fin n) (x : ℕ) :=
  RouteTheorem.compile (PostBridge.compile T) (PostBridge.base p) (io x)
theorem route (h : Partrec f) :
    ∃ (n : ℕ) (p : Fin n) (T : PostBridge.P n), ∀ x w,
      Beacon.Answer Bare.orbit (seed T p x) w ↔ ∃ y, y ∈ f x ∧ w=io y := by
  obtain ⟨n,p,T,a⟩ := post h
  exact ⟨n,p,T,fun x w => (RouteTheorem.post T p (io x) w).symm.trans (a x w)⟩

theorem naturals (h : Partrec f) :
    ∃ (n : ℕ) (p : Fin n) (T : PostBridge.P n), ∀ x y,
      y ∈ f x ↔ Beacon.Answer Bare.orbit (seed T p x) (io y) := by
  obtain ⟨n,p,T,a⟩ := route h
  refine ⟨n,p,T,fun x y => ?_⟩
  rw [a]
  constructor
  · intro b; exact ⟨y,b,rfl⟩
  · rintro ⟨v,hv,e⟩; exact index y v e ▸ hv

#print axioms Adapter.graph
#print axioms post
#print axioms route
#print axioms naturals
/-- Fixed injective external code. No part of the simulated function is evaluated here. -/
def coded {α : Type} [Primcodable α] (x : α) := io (Encodable.encode x)
theorem coded_injective {α : Type} [Primcodable α] : Function.Injective (@coded α _) := by
  intro x y e
  exact Encodable.encode_injective (index _ _ e)

theorem generic {α β : Type} [Primcodable α] [Primcodable β] {F : α →. β} (h : Partrec F) :
    ∃ (n : ℕ) (p : Fin n) (T : PostBridge.P n), ∀ (x : α) (w : List Bool),
      Beacon.Answer Bare.orbit (seed T p (Encodable.encode x)) w ↔
      ∃ y, y ∈ F x ∧ w=coded y := by
  let g : ℕ →. ℕ := fun k =>
    Part.bind (Encodable.decode (α:=α) k) (fun a => (F a).map Encodable.encode)
  have hg : Partrec g := Partrec.nat_iff.mpr h
  obtain ⟨n,p,T,a⟩ := route hg
  refine ⟨n,p,T,fun x w => ?_⟩
  have b : g (Encodable.encode x) = Part.map Encodable.encode (F x) := by
    simp [g,Encodable.encodek]
  rw [a,b]
  constructor
  · rintro ⟨k,v,e⟩
    obtain ⟨y,d,rfl⟩ := (Part.mem_map_iff _).mp v
    exact ⟨y,d,e⟩
  · rintro ⟨y,d,e⟩
    exact ⟨_,Part.mem_map Encodable.encode d,e⟩

theorem words {F : List Bool →. List Bool} (h : Partrec F) :
    ∃ (n : ℕ) (p : Fin n) (T : PostBridge.P n), ∀ (x w : List Bool),
      Beacon.Answer Bare.orbit (seed T p (Encodable.encode x)) w ↔
      ∃ y, y ∈ F x ∧ w=coded y := generic h

/-- A single finite Post table, chosen before the program index and input. -/
theorem oneTable :
    ∃ (n : ℕ) (p : Fin n) (T : PostBridge.P n), ∀ (c : Nat.Partrec.Code) (x : ℕ) (w : List Bool),
      Beacon.Answer Bare.orbit (seed T p (Encodable.encode (c,x))) w ↔
      ∃ y, y ∈ Nat.Partrec.Code.eval c x ∧ w=coded y := by
  have h : Partrec (fun a : Nat.Partrec.Code × ℕ => Nat.Partrec.Code.eval a.1 a.2) :=
    Nat.Partrec.Code.eval_part
  obtain ⟨n,p,T,k⟩ := generic h
  exact ⟨n,p,T,fun c x w => k (c,x) w⟩

#print axioms coded_injective
#print axioms generic
#print axioms words
#print axioms oneTable
end
#print axioms graph1
#print axioms faithful
#print axioms reduction
#print axioms finite0
#print axioms binaryGraph
end StandardBridge
