import F50Track

/- Keep the suffix outside the bank. This applies to every independent
   development of both boot arguments, including the zero pad. -/
namespace Fixed50.Screen
open Bare Bare.Tree Relay Physical Free Contract
open Relay.Fresh (Cut Level atLevel)
open Relay.Occurrence (Surprise Barrier Region Stage)
open Relay.Fibre (Live)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {x y : Tree} {w : Word} {l : List Tree} {t : Level} {P : Tree → Prop}

theorem offExtra (f : Rel (extra w) l) (k : Beacon.On (chain x l)) : Beacon.On x := by
  have g : Rel (args (chain x (extra w)) []) (args (chain x l) []) := by
    rw [argsChain,argsChain,List.append_nil,List.append_nil]
    exact Free.preArgs x f
  have d := (Beacon.transport g 2).mpr k
  rw [argsChain,List.append_nil] at d
  have z : Beacon.flag ∉ extra w := by
    intro t
    rcases List.mem_cons.mp t with t|t
    · cases t
    · rcases List.mem_cons.mp t with t|t
      · cases t
      · cases t
  exact Fresh.dropFlag (args x []) _ z (by rw [← BinaryShell.argCat,List.nil_append];exact d)

theorem addPad (h : Barrier x)
    (f : Rel (extra w) l) : Barrier (chain x l) := by
  obtain ⟨_,d,t⟩ := h
  exact ⟨_,Free.under d (same l),by rw [ignore f];exact t⟩

theorem trimPad (h : Surprise (chain x l))
    (f : Rel (extra w) l) (v' : Live x) : Surprise x := by
  obtain ⟨a,b,y,p,i,d,e⟩ := h
  obtain ⟨z,s,rfl,u,k⟩ := Fibre.separate v' p
  rw [ignore f] at a
  rw [ignore (Cone.compose f k)] at e
  exact ⟨a,fun h => b (addPad h f),z,u,i,d,e⟩

theorem extendRegion (h : Region P x) :
    Region P (chain x (extra w)) := by
  refine ⟨h.live.extra _,?_,?_⟩
  · intro a s e i k
    obtain ⟨z,l,eq,m,f⟩ := Fibre.separate h.live e
    rw [eq] at k
    have d := trimPad k f (h.live.down m)
    rcases Occurrence.compare eq.symm with ⟨t,rfl⟩|⟨t,rfl⟩
    · exact h.descent _ _ m i d
    · exact Tagged.enlarge (h.descent z [] m (h.live.down m) d) t
  · intro y p a b d
    obtain ⟨_,_,rfl,u,f⟩ := Fibre.separate h.live p
    rw [ignore f] at d
    exact h.branches _ u a b d

theorem extendStage (h : Stage P t) :
    Stage P (t.1,t.2++extra w) := by
  refine ⟨h.active,?_,?_⟩
  · rintro x ⟨b,r,rfl,k,d⟩
    obtain ⟨l,s,rfl,f,e⟩ := SignalPath.strip (r:=t.2) (l:=extra w) d
    rw [← Growth.cat]
    exact addPad (h.closed _ ⟨b,l,rfl,k,f⟩) e
  · unfold atLevel
    rw [← Growth.cat]
    exact extendRegion h.region

theorem carryCut (h : Cut x y) (e : Live x) :
    Cut (chain x (extra w)) (chain y (extra w)) := by
  intro z f k
  obtain ⟨y,r,rfl,t,l⟩ := Fibre.separate e f
  have q : ¬ Early.Clear y := fun d =>
    k ⟨by rw [ignore l];exact d.1,fun j => d.2 (offExtra l j)⟩
  exact Free.under (h _ t q) l

theorem beforeBoot (w : Word) :
    Cut (seed w) (chain (Safety.core w) (extra w)) := by
  intro x h z
  rcases (shell w).1.2 _ h with e|e
  · exact e
  · have off : Beacon.On x := Classical.byContradiction (fun g => z ⟨congrArg Prod.snd e,g⟩)
    exact Fresh.initialOff controller (Safety.body w) h off

theorem paidBoot (d : Stage P t) (h : Cut (Safety.core w) (atLevel t))
    (e : orbit (Safety.core w) 10=some (atLevel t)) : Region P (seed w) := by
  have b : orbit (seed w) 3=some (chain (Safety.core w) (extra w)) := by rfl
  have active := d.region.live.up (Free.path e)
  have cut := (beforeBoot w).join (carryCut (w:=w) h active)
  have o := (Intact.addition b 10).trans (Intact.more e (extra w))
  unfold atLevel at cut o
  rw [Growth.cat] at cut o
  exact (extendStage (w:=w) d).pull cut (Tagged.short o (by decide))
    ((active.extra _).up (Free.path b))

#print axioms Fixed50.Screen.offExtra
#print axioms Fixed50.Screen.addPad
#print axioms Fixed50.Screen.trimPad
#print axioms Fixed50.Screen.extendRegion
#print axioms Fixed50.Screen.extendStage
#print axioms Fixed50.Screen.carryCut
#print axioms Fixed50.Screen.beforeBoot
#print axioms Fixed50.Screen.paidBoot
end Fixed50.Screen
