import F50Recorded

/- Recheck the journal from the two bank laws. These variants retain the
   physical terms, read functions and indexed predicates of the closed
   theorems. Neither the 47 proofs nor the assembly of the bank is an
   input of the individual exported proof terms. -/

namespace Fixed50.Retrospect
open Bare Bare.Tree Relay Physical Engine Stacks
open Fixed50.Logbook (At missStep winStep)
open Fixed50.Price (Journey wrapped)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

variable {s u : Config} {w p z : Word} {js ids : List Nat} {x : Tree}
  {j : Nat} {a b d : List Line}
variable (bank : _root_.Fixed50.Simulation.Laws)
include bank

theorem oneUsing (h : At w js rows s x) (g : step s = some (j,u)) :
    ∃ n y, 0 < n ∧ Beacon.Trace n x y ∧ At w (js++[j]) rows u y := by
  obtain ⟨a,i,t,e,es,d,f,k,v,l,rfl,rfl⟩ := Fixed50.first g
  have b : rows = ([] ++ a) ++ i::t := d
  have u : At w js (a++i::t) s x := d ▸ h
  obtain ⟨m,y,_,q,h'⟩ := bypassOfLaws bank b f u
  obtain ⟨n,y',pos,r,e'⟩ := winStep bank d h' k v l
  exact ⟨m+n,y',by omega,q.comp r,e'⟩

theorem manyUsing (t : Journey s ids u) (h : At w js rows s x) :
    ∃ n y, ids.length ≤ n ∧ Beacon.Trace n x y ∧ At w (js++ids) rows u y := by
  induction t generalizing x js with
  | nil => exact ⟨0,x,Nat.le_refl _,.nil _,by simpa using h⟩
  | cons a _ ih =>
    obtain ⟨n,y,g,v,k⟩ := oneUsing bank h a
    obtain ⟨m,z,f,l,j⟩ := ih k
    rw [List.append_assoc,List.singleton_append] at j
    exact ⟨n+m,z,by rw [List.length_cons];omega,v.comp l,j⟩

theorem reachedUsing (t : Journey (start p z) js s)
    (d₀ : rows = a ++ d) (f : ∀ i ∈ a, enabled i s = false) :
    let w := channel p z
    ∃ n y, 13 + js.length + a.length ≤ n ∧
      Visits (seed w) n (wrapped w y) ∧ At w js d s y := by
  let w := channel p z
  obtain ⟨l,g,e,j⟩ := Safety.beginAt w
  have ctrl := Safety.prog rows
  have loaded := Safety.loaded w
  have old : Stack .right (Orientation.bottom controller) (data w) (Safety.body w) :=
    Machine.load (Stacks.bottom ctrl) (Safety.large w)
  have h : At w [] rows (start p z) (Safety.cursor rows (Safety.firstArg w) l) :=
    ⟨_,l,.init w (positive p z),old.shift (Safety.head w)
      ⟨fun _ a => ⟨_,move7 ctrl loaded a⟩,fun _ a => ⟨_,move8 ctrl loaded a⟩⟩,
      g,j,Votes.root w,rfl⟩
  obtain ⟨m,y,k,v,u⟩ := manyUsing bank t h
  have u' : At w js (a++d) s y := d₀ ▸ u
  have pos : rows = ([] ++ a) ++ d := d₀
  obtain ⟨n,r,b,l',u''⟩ := bypassOfLaws bank pos f u'
  have ar := Simulation.active (Logbook.forget u'')
  have path := BinaryShell.liftTrace controller (Safety.body w) ((e.comp v).comp l') ar
  have ar' : 3 ≤ LeftmostH.ar (app r (BinaryShell.residue controller (Safety.body w))) :=
    Nat.le_trans ar (Nat.le_succ _)
  have endAr : 3 ≤ LeftmostH.ar (wrapped w r) := Nat.le_trans ar' (Nat.le_succ _)
  have lifted := Boot.liftTrace path ar'
  have lo := lifted.base.endAt
  have head := (LeftmostH.atTime _ _ _ endAr).mpr lo
  exact ⟨1+(2+(10+m+n)),r,by omega,⟨lifted,head,lo⟩,u''⟩

end Fixed50.Retrospect

namespace Fixed50.Receipt
open Bare Bare.Tree Relay Physical
open Fixed50.Price (Journey wrapped)
open Fixed50.Retrospect (Visits)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

variable {t x y : Tree} {n m : Nat} {p z : Word} {js : List Nat} {a : Rows.State}
variable (bank : _root_.Fixed50.Simulation.Laws)
include bank

theorem contentsUsing (j : Journey (start p z) js (.run a)) (stop : a.pc = .stop) :
    let w := channel p z
    ∃ n x, First (seed w) n x ∧ original x = some (p,z) ∧
      Votes.Seen (extract x) (Safety.body w) js [] a.out ∧
      Stacks.Stack .right (Orientation.bottom controller) (Logbook.archive w js) (extract x) ∧
      ∃ l, x = wrapped w (Safety.cursor [] (extract x) l) ∧ Beacon.Notes l a.out := by
  let w := channel p z
  obtain ⟨k,_,_,e,y,l,_,stack,log,_,bill,rfl⟩ :=
    Retrospect.reachedUsing bank j (a:=rows) (d:=[]) (by simp) (Simulation.disabled stop)
  let x := wrapped w (Safety.cursor [] y l)
  have f : extract x = y := index w y l
  have b : Votes.Seen (extract x) (Safety.body w) js [] a.out := by
    rw [f]
    exact bill
  have g : original x = some (p,z) := by
    rw [original,account,b.1]
    exact Isolation.recall (p:=p) (z:=z) (Free.Path.nil _)
  exact ⟨k,x,⟨e,on w y l⟩,g,b,by rw [f];exact stack,l,by rewrite [f]; rfl,log⟩

end Fixed50.Receipt

namespace Fixed50.ReceiptRoot
open Bare Relay Physical
open Fixed50.Receipt (First original account)
open Fixed50.Result (tree)
open Fixed50.Price (Journey)
open LinearBridge (literal)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

variable {n : Nat} {q : Fin n} {M : ROM.Machine n} {z w x y : Word} {t u : Tree} {i j : Nat}
variable (bank : _root_.Fixed50.Simulation.Laws)
include bank

theorem realizesUsing (h : LogProof.Result (M false) (Contract.input q z) w) :
    ∃ k t, First (atInput q M z) k t ∧ Replay (file q M) z t ∧ (account t).out = w := by
  obtain ⟨ds,a,s,st,e,g⟩ := EndCost.report ((Cycle.graph q M [] z w).mp h)
  let p := file q M
  have v : Journey (scan p z) ds (.run a) := g
  have run := ExactMemory.join (Price.quiet (loading p z).1) v
  obtain ⟨k,t,f,r,b,_⟩ := Receipt.contentsUsing bank run st
  have o : (account t).out = a.out := congrArg Strip.Account.out b.1
  exact ⟨k,t,f,⟨r,ds,a,s,st,v,congrArg Strip.Account.ids b.1,o⟩,o.trans e⟩

theorem faithfulUsing (f : First (atInput q M z) i t) :
    Replay (file q M) z t ∧ LogProof.Result (M false) (Contract.input q z) (account t).out := by
  have r : BinaryLift.Source (atInput q M z) (LogProof.Result (M false) (Contract.input q z)) :=
    Simulation.source bank q M z
  have g : ∃ w, LogProof.Result (M false) (Contract.input q z) w := by
    by_contra no
    obtain ⟨_,_,gt,tr,_⟩ := r.divergence no i
    exact tr.before gt f.1.2.2 f.2
  obtain ⟨w,h⟩ := g
  obtain ⟨k,u,v,b,e⟩ := realizesUsing bank (M:=M) h
  have a := (Receipt.unique f v).2
  rw [a,e]
  exact ⟨b,h⟩

theorem verifiedUsing {T : Tape.TM n} {f : Word →. Word} (h : WordRoot.Program q T f) :
    Recovered (file q (Blocks.twin T)) f := by
  let M := Blocks.twin T
  have value (x : Word) (k : Nat) (t : Tree) (b : First (atInput q M (Standard.input x)) k t) :
      Standard.out (account t).out ∈ f x := by
    obtain ⟨y,g,e⟩ := (h.source x _).mp (faithfulUsing bank b).2
    rw [e,show Standard.out (literal y)=y from Standard.recoverWord y]
    exact g
  constructor
  · intro x y
    constructor
    · intro g
      have c := (h.source x (literal y)).mpr ⟨y,g,rfl⟩
      obtain ⟨j,u,e,_,k⟩ := realizesUsing bank (M:=M) c
      exact ⟨j,u,e,by rw [k];exact Standard.recoverWord _⟩
    · rintro ⟨j,u,e,rfl⟩
      exact value x j u e
  · intro x i t e
    have d := h.decoded x
    obtain ⟨j,ev,_⟩ := d.success _ (value x i t e)
    have u := synchronous d.active e ev
    have b : First (atInput q M (Standard.input x)) i t := e
    exact ⟨(faithfulUsing bank b).1,u.symm ▸ ev⟩

end
end Fixed50.ReceiptRoot

namespace Fixed50.TerminalView
open Bare Bare.Tree Relay Physical Free
open Beacon (On)
open Fixed50.FinalCone (atEnd argument origin)
open Fixed50.Receipt (First account extract)
open Fixed50.ReceiptRoot (Replay)
open Fixed50.Result (tree)
open Fixed50.Seam (Below assemble)
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 12288

variable {p z x y : Word} {a t u : Tree} {i n : Nat} {q : Fin n} {T : Tape.TM n}
  {f : Word →. Word}
variable (bank : _root_.Fixed50.Simulation.Laws)
include bank

theorem formUsing (e : First (seed (channel p z)) i t) (v : Replay p z t) :
    ∃ r, t = atEnd (extract t) r ∧ Beacon.Notes r (account t).out := by
  obtain ⟨_,js,b,_,stop,m,_,o⟩ := v
  have j := ExactMemory.join (Price.quiet (loading p z).1) m
  obtain ⟨_,a,g,_,_,_,l,h,d⟩ := Receipt.contentsUsing bank j stop
  have eq := (Receipt.unique e g).2
  rw [o,eq]
  let w := channel p z
  let body := Safety.body w
  have k := Boot.appendNotes (BinaryShell.appendNotes d controller body) 0 (BinaryShell.data body)
  refine ⟨_,?_,k⟩
  refine h.trans ?_
  change Price.wrapped w (Safety.cursor [] (extract a) l) =
    Contract.chain (app (program []) (Start.request (extract a)))
      ((l ++ [BinaryShell.residue controller body]) ++ [Boot.pad body])
  rewrite [Beacon.chainAppend,Beacon.chainAppend]; rfl

theorem suffixUsing (e : First (seed (channel p z)) i t) (v : Replay p z t) :
    ∃ r, Beacon.Trace i (seed (channel p z)) (atEnd (extract t) r) ∧
      Beacon.Notes r (account t).out ∧
      (∀ u, Path (seed (channel p z)) u ∧ On u ↔
        ∃! c, Below (origin (extract t) r) c ∧ u = assemble c) ∧
      ∀ b, Path (extract t) b ↔
        ∃ u, Path (seed (channel p z)) u ∧ On u ∧ argument u = some b := by
  obtain ⟨r,h,d⟩ := formUsing bank e v
  have g : Beacon.Trace i (seed (channel p z)) (atEnd (extract t) r) :=
    Eq.mp (congrArg (Beacon.Trace i (seed (channel p z))) h) e.1.1
  refine ⟨r,g,d,FinalCone.product g d,fun b => ?_⟩
  rw [FinalCone.range (z:=extract t) d b]
  apply exists_congr
  intro u
  rw [← FinalCone.illuminated g u,and_assoc]

end
end Fixed50.TerminalView

namespace Fixed50.Decisions
open Bare Relay Physical
open Fixed50.Receipt (First account extract)
open Fixed50.Votes (pos packet)
open Fixed50.Result (tree)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

variable {p z : Word} {n i : Nat} {t : Tree}
variable (bank : _root_.Fixed50.Simulation.Laws)
include bank

theorem actualUsing (h : First (seed (channel p z)) i t) (v : ReceiptRoot.Replay p z t) :
    Accurate t := by
  obtain ⟨_,js,a,_,stop,g,b,c⟩ := v
  have j := ExactMemory.join (Price.quiet (loading p z).1) g
  obtain ⟨_,u,f,_,seen,_⟩ := Receipt.contentsUsing bank j stop
  have k := (Receipt.unique h f).2
  unfold Accurate
  rw [b,c,k]
  exact ⟨seen.2.1.trans (Votes.endWord _),seen.2.2⟩

end
end Fixed50.Decisions

namespace Fixed50.Stationary
open Bare Bare.Tree Relay Physical Free
open Fixed50.FinalCone (atEnd argument)
open Fixed50.Receipt (First account extract)
open Fixed50.ReceiptRoot (Replay)
open Fixed50.Result (tree)
open Fixed50.Observable (state bits decodeBits)
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 12288

variable {a t u : Tree} {i j n : Nat} {q : Fin n} {T : Tape.TM n} {x y p : Word}
  {f : Word →. Word}
variable (bank : _root_.Fixed50.Simulation.Laws)
include bank

theorem freezeUsing (e : First (tree p x) i t) (v : Replay p (Standard.input x) t) (j : Nat) :
    let a := tree p x
    let u := state a (i+j)
    orbit a (i+j) = some u ∧ LeftmostH.iter a (i+j) = some u ∧
    argument u = some (extract t) ∧ record u = account t ∧
    sourcePair u = some (p,x) ∧ (trials u).control.val = 50 ∧
    (trials u).tags = (account t).ids ∧ (trials u).word = (account t).out ∧
    TerminalView.read u = some (Standard.out (account t).out) := by
  let a := tree p x
  obtain ⟨r,h,d⟩ := TerminalView.formUsing bank (p:=p) (z:=Standard.input x) e v
  have g : orbit a i = some (atEnd (extract t) r) := e.1.2.1.trans (congrArg some h)
  obtain ⟨b,w,vb,o,l,iv,r₁,_⟩ := FinalCone.unchanged d g j
  have k : locate w = extract t := by rewrite [locate,r₁]; rfl
  have u : record w = account t := by rewrite [record,k]; rfl
  have z : trials w = TrialReader.read (Decisions.stream t) := by
    rewrite [trials,k]; rfl
  have acc := Decisions.actualUsing bank (p:=p) (z:=Standard.input x) e v
  obtain ⟨c,f,bitsOk⟩ := TrialReader.checked acc
  have active := (LastFlag.three b).mpr (Fibre.never.down (Free.path vb)).wide
  have raw : LastFlag.answer w = some (account t).out := by
    simp [LastFlag.answer,iv,active,Lock.stable d.1 (Free.same _)]
  dsimp only
  rw [Observable.atTime o]
  refine ⟨o,l,r₁,u,?_,?_,?_,?_,?_⟩
  · rw [sourcePair,u]
    exact TrialReader.input v.1
  · rw [z,c]
  · rw [z,f]
  · rw [z,bitsOk]
  · rewrite [TerminalView.read,raw]; rfl

theorem reachUsing (s : WordRoot.Program q T f) (x y : Word) :
    let p := file q (Blocks.twin T)
    y ∈ f x ↔ ∃ i t, Stable (tree p x) p x y i t := by
  let p := file q (Blocks.twin T)
  let a := tree p x
  have d := ReceiptRoot.verifiedUsing bank s
  constructor
  · intro j
    obtain ⟨k,b,e,v⟩ := (d.1 x y).mp j
    obtain ⟨r,ev⟩ := d.2 x k b e
    rw [v] at ev
    refine ⟨k,b,e,r,ev,?_,?_⟩
    · intro u g on
      obtain ⟨l,h,g'⟩ := TerminalView.formUsing bank (p:=p) (z:=Standard.input x) e r
      have t₁ : Beacon.Trace k a (atEnd (extract b) l) :=
        Eq.mp (congrArg (Beacon.Trace k a) h) e.1.1
      have k₁ := (LastFlag.complete g' ((FinalCone.illuminated t₁ u).mp ⟨g,on⟩)).1
      rw [TerminalView.read,k₁,Option.map_some,v]
    · intro m
      obtain ⟨_,_,u,a₁,b₁,c,g,h,k₁⟩ := freezeUsing bank (p:=p) (x:=x) e r m
      exact ⟨u,a₁,b₁,c,g,(congrArg Standard.out h).trans v,
        k₁.trans (congrArg some v),(ev.2.1 (k+m) (Nat.le_add_right k m)).2.1⟩
  · rintro ⟨k,t,h⟩
    exact ((s.decoded x).unrestricted y).mpr ⟨_,Free.path (Observable.trajectory
      (s.decoded x).active k).1,(h.2.2.1.2.1 k (Nat.le_refl k)).1⟩

end
end Fixed50.Stationary

namespace Fixed50.AgreementAfter
open Bare Relay Physical Free
open Growth (leaves)
open OutputGuard (J)
open Fixed50.Receipt (First extract)
open Fixed50.ReceiptRoot (Replay)
open Fixed50.Result (tree)
open Fixed50.Observable (state bits decodeBits)
open Fixed50.TailLaw (jump stream duplicate)
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 12288

variable {a t u z : Tree} {i n : Nat} {q : Fin n} {T : Tape.TM n} {p x y : Word}
  {f : Word →. Word}
variable (bank : _root_.Fixed50.Simulation.Laws)
include bank

theorem terminalUsing (e : First (tree p x) i t) (v : Replay p (Standard.input x) t) :
    Tail (tree p x) i J := by
  obtain ⟨r,h,_⟩ := TerminalView.formUsing bank (p:=p) (z:=Standard.input x) e v
  exact ofCut (r:=Beacon.flag :: Start.request (extract t) :: r)
    Fibre.never (e.1.2.1.trans (congrArg some h))

/-- If free steps have changed the clock, subsequent head growth is
    governed by that reduct, whose syntax the inverse actually recovers. -/

theorem resumedUsing (e : First (tree p x) i t) (v : Replay p (Standard.input x) t)
    (path : Path (tree p x) u) (live : Beacon.On u) :
    ∃ c, Seam.inspect u = some c ∧ Path J c.clock ∧
      Path (extract t) c.carrier ∧ Tail u 0 c.clock ∧
      ∀ j, Seam.inspect (state u j) = some ⟨state c.clock j,c.carrier,c.notes⟩ := by
  obtain ⟨r,d,h,_⟩ := TerminalView.suffixUsing bank (p:=p) (z:=Standard.input x) e v
  have b := (FinalCone.illuminated d u).mp ⟨path,live⟩
  have k := FinalCone.valid h.2 (extract t)
  obtain ⟨c,q,eq,f⟩ := Seam.separate k b
  have g := Seam.valid k q
  let l := Beacon.flag :: Start.request c.carrier :: c.notes
  have start : orbit u 0 = some (Contract.chain c.clock l) := congrArg some eq
  refine ⟨c,f,q.1,q.2.1,ofCut g.1 start,fun j => ?_⟩
  have e₁ := TailLaw.frame g.1 start j
  rw [Nat.zero_add] at e₁
  rw [e₁]
  exact Seam.inverse (a:=⟨state c.clock j,c.carrier,c.notes⟩) g.2

theorem dataUsing (s : WordRoot.Program q T f) (x y : Word) :
    let p := file q (Blocks.twin T)
    let a := tree p x
    y ∈ f x ↔ ∃ i t, Stationary.Stable a p x y i t ∧ Tail a i J ∧
      ∀ j, decodeBits (bits a i ++ bits J j) = some y := by
  let p := file q (Blocks.twin T)
  let a := tree p x
  dsimp only
  have r : y ∈ f x ↔ ∃ i t, Stationary.Stable a p x y i t := Stationary.reachUsing bank s x y
  refine r.trans ?_
  constructor
  · rintro ⟨k,b,h⟩
    have tail := terminalUsing bank (p:=p) (x:=x) h.1 h.2.1
    refine ⟨k,b,h,tail,fun j => ?_⟩
    rw [← tail.parity]
    exact (h.2.2.1.2.1 (k+j) (Nat.le_add_right k j)).2.1
  · rintro ⟨k,b,h,_⟩
    exact ⟨k,b,h⟩

end
end Fixed50.AgreementAfter

#print axioms Fixed50.Retrospect.reachedUsing
#print axioms Fixed50.Receipt.contentsUsing
#print axioms Fixed50.ReceiptRoot.verifiedUsing
#print axioms Fixed50.Decisions.actualUsing
#print axioms Fixed50.AgreementAfter.resumedUsing
#print axioms Fixed50.AgreementAfter.dataUsing
