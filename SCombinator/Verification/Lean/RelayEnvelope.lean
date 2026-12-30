import RelaySteps

/- At phase rho, view x (e y) can also transmit the request.
   Keep the earlier grammar intact and prove closure for this superset. -/
namespace Relay.Envelope
open Language Product
open Witness (sample bits opening beginTrace)
open Arcs (Covered encoding valuation execution neutral concat)
open Bare Growth Contract
set_option maxHeartbeats 2600000
set_option maxRecDepth 12288

def extra : List Arc :=
  [(5,0,[true,true,true,true,true,true,true,true]),
   (5,0,[true,true,true,false,false,false,false,false]),
   (5,0,[false,false,false,true,true,true,true,true]),
   (5,0,[false,false,false,false,false,false,false,false])]
def choices (s : Nat) := offers s ++ if s = 5 then extra else []
theorem old {a : Arc} {s : Nat} (h : a ∈ offers s) : a ∈ choices s :=
  List.mem_append.mpr (Or.inl h)
theorem more :
    (entries 5).all (fun x => extra.all (inspect x)) = true := by rfl'
theorem closed (s : Nat) :
    (entries s).all (fun x => (choices s).all (inspect x)) = true := by
  apply List.all_eq_true.mpr
  intro x mem
  rw [choices,List.all_append,List.all_eq_true.mp (Language.certificate s) x mem]
  by_cases h : s=5
  · subst s
    exact List.all_eq_true.mp more x mem
  · rw [ite_eq_right h]
    rfl

inductive Walk : Nat → Nat → List Bool → List Nat → Prop where
  | nil (s c : Nat) : Walk s c [] []
  | step {s c : Nat} {a : Arc} {bs os} :
      c ≠ 3 → a ∈ choices s →
      Walk a.1 (count c a.2.1) bs os →
      Walk s c (a.2.2 ++ bs) (cues c a.2.1 0 a.2.2 ++ os)
  | done (s : Nat) (bs : List Bool) : Walk s 3 bs (bs.map (fun _ => 0))

theorem invariant {s c w u} (p : Walk s c w u) {q : Nat} (h : Good s c q) :
    allowed q w ∧ expected q w = u := by
  induction p generalizing q with
  | nil => exact ⟨True.intro,rfl⟩
  | done s bs =>
    have e : q=103 := h
    subst q
    exact quiet bs
  | @step s c a bs os nc mem _ ih =>
    rw [Good,ite_eq_right nc] at h
    have d := List.all_eq_true.mp (List.all_eq_true.mp (closed s) (q,c) h) a mem
    change decide (advance q a.2.2 ≠ 0 ∧ Good a.1 (count c a.2.1) (advance q a.2.2) ∧
      expected q a.2.2 = cues c a.2.1 0 a.2.2) = true at d
    obtain ⟨n,t,v⟩ := of_decide_eq_true d
    obtain ⟨safe,e⟩ := ih t
    obtain ⟨safe',f⟩ := join _ _ _ n safe
    exact ⟨safe',by rw [f,v,e]⟩

theorem signals {bs os} (p : Walk 0 0 bs os) :
    Product.read small 1 bs = os ∧ Product.read Product.large 1 bs = os ∧ Product.read word 1 bs = os.map Product.erase := by
  obtain ⟨safe,e⟩ := invariant p initial
  have g := accurate bs 1 ⟨by decide,by decide⟩ safe
  rw [Product.start.1,Product.start.2.1,Product.start.2.2,e] at g
  exact g

theorem prefixes {bs os} (p : Walk 0 0 bs os) (k : Nat) :
    Product.read small 1 (bs.take k) = os.take k ∧
    Product.read Product.large 1 (bs.take k) = os.take k ∧
    Product.read word 1 (bs.take k) = (os.take k).map Product.erase := by
  obtain ⟨a,b,c⟩ := signals p
  rw [Language.take,Language.take,Language.take,a,b,c,List.map_take]
  exact ⟨rfl,rfl,rfl⟩

def link (s c t d : Nat) (bs : List Bool) (os : List Nat) : Prop :=
  ∀ {u v}, Walk t d u v → Walk s c (bs++u) (os++v)
theorem compose {s c t d i j : Nat} {b o b' o'} (h : link s c t d b o)
    (g : link t d i j b' o') : link s c i j (b++b') (o++o') := by
  intro u v a
  rw [List.append_assoc,List.append_assoc]
  exact h (g a)
theorem arc {s c : Nat} (a : Arc) (h : c ≠ 3) (e : a ∈ choices s) :
    link s c a.1 (count c a.2.1) a.2.2 (cues c a.2.1 0 a.2.2) :=
  fun p => Walk.step h e p

theorem first (a b : Nat) (pa : a < 2) (pb : b < 2) :
    link 0 0 7 0 (opening a b) (List.replicate 13 0) := by
  intro bs os p
  have ha : a=0 ∨ a=1 := by omega
  have hb : b=0 ∨ b=1 := by omega
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact (Walk.step (s:=0) (c:=0) (a:=(1,0,[true])) (by decide) (old (by decide))
      (Walk.step (s:=1) (c:=0) (a:=(10,0,[true,false])) (by decide) (old (by decide))
      (Walk.step (s:=10) (c:=0) (a:=(2,0,[false,false,false])) (by decide) (old (by decide))
      (Walk.step (s:=2) (c:=0) (a:=(7,0,[true,false,false,true,true,false,false])) (by decide) (old (by decide))
      p))))
  · exact (Walk.step (s:=0) (c:=0) (a:=(1,0,[false])) (by decide) (old (by decide))
      (Walk.step (s:=1) (c:=0) (a:=(10,0,[false,true])) (by decide) (old (by decide))
      (Walk.step (s:=10) (c:=0) (a:=(2,0,[true,true,true])) (by decide) (old (by decide))
      (Walk.step (s:=2) (c:=0) (a:=(7,0,[false,true,true,true,true,false,true])) (by decide) (old (by decide))
      p))))
  · exact (Walk.step (s:=0) (c:=0) (a:=(1,0,[true])) (by decide) (old (by decide))
      (Walk.step (s:=1) (c:=0) (a:=(10,0,[true,true])) (by decide) (old (by decide))
      (Walk.step (s:=10) (c:=0) (a:=(2,0,[true,true,true])) (by decide) (old (by decide))
      (Walk.step (s:=2) (c:=0) (a:=(7,0,[true,true,true,true,true,true,true])) (by decide) (old (by decide))
      p))))
  · exact (Walk.step (s:=0) (c:=0) (a:=(1,0,[false])) (by decide) (old (by decide))
      (Walk.step (s:=1) (c:=0) (a:=(10,0,[false,false])) (by decide) (old (by decide))
      (Walk.step (s:=10) (c:=0) (a:=(2,0,[false,false,false])) (by decide) (old (by decide))
      (Walk.step (s:=2) (c:=0) (a:=(7,0,[false,false,false,true,true,true,false])) (by decide) (old (by decide))
      p))))

theorem transport (p r : Tree) (n : Nat) {os}
    (h : Walk 7 0 (sample (Opening.finish p r) n) os) :
    Walk 0 0 (sample (Boot.seed p r) (13+n)) (List.replicate 13 0 ++ os) := by
  rw [beginTrace]
  exact first _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h

def Path (s t : Nat) (x y : Tree) : Prop :=
  ∀ l, ∃ d l', Trace (chain x l) d (chain y l') ∧
    ∀ c, c ≠ 3 → link s c t c (bits d) (List.replicate d.length 0)

variable {s i t : Nat} {x y z : Tree}

theorem Path.trans (h : Path s i x y) (j : Path i t y z) : Path s t x z := by
  intro l
  obtain ⟨d,r,a,b⟩ := h l
  obtain ⟨f,w,g,k⟩ := j r
  refine ⟨_,_,concat a g rfl,fun c n => ?_⟩
  rw [bits,List.map_append,List.length_append,← List.replicate_append_replicate]
  exact compose (b c n) (k c n)
theorem Path.refl (s : Nat) (x : Tree) : Path s s x x :=
  fun l => ⟨[],l,.nil _,fun _ _ {_ _} h => h⟩

theorem sound {r : Rule} (ok : RuleValid r)
    (test : ∀ v, (t,0,encoding r v) ∈ choices s) (v : Env) :
    Path s t (erase v r.input) (erase v r.output) := by
  intro l
  obtain ⟨d,w,g,_,e⟩ := execution ok v l
  refine ⟨_,_,g,fun c h => ?_⟩
  have k : link s c t c (bits d) (cues c 0 0 (bits d)) := arc (s:=s) (t,0,bits d) h (by rw [e]; exact test _)
  rw [neutral,show (bits d).length=d.length by simp [bits]] at k
  intro u z j
  exact k j

theorem applyRule {s t : Nat} {r : Rule} (a : Covered s t 0 r) (ok : RuleValid r) (v : Env) :
    Path s t (erase v r.input) (erase v r.output) := sound ok (fun w => old (a.edge w)) v

theorem eighteen (v : Slot → Bool) : (5,0,encoding Table.rule18 v) ∈ choices 5 := by
  apply List.mem_append.mpr
  right
  change (5,0,encoding Table.rule18 v) ∈ extra
  have g : ∀ x y z p q h Q k : Bool, decide
      ((5,0,encoding Table.rule18 (valuation x y z p q h Q k)) ∈ extra) = true := by
    intro x y z p q h Q k
    cases x <;> cases y <;> cases z <;> cases p <;> rfl'
  have e : valuation (v .x) (v .y) (v .z) (v .p) (v .q) (v .h) (v .Q) (v .k) = v := by
    funext j
    cases j <;> rfl
  rw [← e]
  exact of_decide_eq_true (g _ _ _ _ _ _ _ _)

#print axioms Relay.Envelope.more
#print axioms Relay.Envelope.closed
#print axioms Relay.Envelope.invariant
#print axioms Relay.Envelope.signals
#print axioms Relay.Envelope.prefixes
#print axioms Relay.Envelope.transport
#print axioms Relay.Envelope.Path.trans
#print axioms Relay.Envelope.applyRule
#print axioms Relay.Envelope.eighteen
end Relay.Envelope
