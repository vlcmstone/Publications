import F50TranscriptEnd

/- Availability of the whole timing argument from Simulation.Laws.
   The continuation invariant follows directly from histories. No need
   to postulate another heap predicate at the entrance to the machine. -/

namespace Fixed50.Future
open Bare Relay Boundaries Physical

theorem closedHistory (bank : Simulation.Laws) : Closed History := by
  intro s r h
  refine ⟨ordinary (bank.reads h),?_⟩
  intro i e g
  obtain ⟨a,t,d,_⟩ := g.reached
  have v : i ∈ rows := by rw [d];simp
  exact .write h v g.guard g.edge g.legal

theorem historyReady (bank : Simulation.Laws) (p z : Word) :
    Ready (start p z) (data (channel p z)) :=
  greatest (closedHistory bank) (.init _ (positive p z))

end Fixed50.Future

namespace Fixed50.Protocol
open Bare Bare.Tree Relay Physical Engine Drive Stacks
open Relay.Ledger (response rhs)
open Fixed50.Future (Ready Silent)
open Safety (cursor)
local infixl:71 " ⊛ " => Bare.Tree.app
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

variable {s u : Config} {i : Line} {a b d t : List Line} {x y z : Tree} {r : List Tree}
variable (bank : _root_.Fixed50.Simulation.Laws)
include bank

theorem lineUsing {w : List Tree} {cost : Nat} (row : rows = a ++ i::t)
    (prior : Silent s a) (h : At (i::t) s r x) (result : Outcome s i t r d u w cost) :
    ∃ n y, cost ≤ n ∧ Beacon.Trace n x y ∧ At d u w y := by
  obtain ⟨z,l,inv,old,log,clean,rfl⟩ := h
  have b := old.size
  have p := Safety.prog rows
  have q := Safety.prog t
  have h := Safety.broad i
  have f := bySnap q b
  have j := move31 b q h (Safety.query i (address t))
  obtain ⟨v,g,k⟩ := ask row prior inv old (bk h f) (Route.saved b q h)
  obtain ⟨m,pay,c⟩ := k.add (Potential.send (enabled i s) h g f p)
  obtain ⟨l₁,o₁,t₁⟩ := (j.thenDo c).applyTo log
  obtain ⟨n,l₂,o₂,t₂⟩ := Trial.route i (enabled i s) f g p o₁
  have mem : i ∈ rows := by rw [row];simp
  have retBig := bret f (rhs g p (enabled i s))
  obtain ⟨y,stack,k',mark,out⟩ := Potential.write bank.writes mem old retBig
    (Route.returned b q g p (enabled i s))
  obtain ⟨l₃,o₃,t₃⟩ := out.applyTo o₂
  have path := Drive.comp t₁ (Drive.comp t₂ t₃)
  have byWriter := stack.size
  cases result with
  | miss off =>
    rw [off] at path o₃ pay
    change 3+11 ≤ m at pay
    unfold Potential.ink at mark
    unfold Potential.miss
    have reset := (move25 g f byWriter).thenDo (move35 b byWriter q)
    obtain ⟨last,note,endPath⟩ := reset.applyTo o₃
    have saved := old.shift (Stacks.bb b byWriter)
      ⟨fun _ h => ⟨_,move38 b h byWriter⟩,fun _ h => ⟨_,move39 b h byWriter⟩⟩
    obtain ⟨tr,c'⟩ := Clean.trace clean (Drive.comp path endPath)
    exact ⟨10+m+(n+k')+22,_,by omega,tr,bridge z y,last,inv,saved,note,c',rfl⟩
  | @hit e es onRow edge ok =>
    rw [onRow] at path o₃ pay
    change 39 + 28*r.length + 13 ≤ m at pay
    unfold Potential.ink at mark
    unfold Potential.extra
    rw [Trial.output edge ok] at o₃
    have reset := move28 g f byWriter p
    obtain ⟨last,note,endPath⟩ := reset.applyTo o₃
    obtain ⟨tr,c'⟩ := Clean.trace clean (Drive.comp path endPath)
    have chosen : Ready (update i e s) (Trial.issued i ++ r) := by
      rw [Trial.issued,edge]
      intro u w d
      exact Future.branch row prior onRow (e:=e) (by rw [edge];simp) ok inv d
    exact ⟨10+m+(n+k')+16,_,by omega,tr,y,last,chosen,stack,note,c',rfl⟩

theorem startAtUsing (p z : Word) :
    ∃ x, Beacon.Trace 10 (Safety.core (channel p z)) x ∧ At rows (start p z) (data (channel p z)) x := by
  let w := channel p z
  have b := Safety.prog rows
  have g := Safety.loaded w
  have k := Safety.head w
  have m : Stack .right (Orientation.bottom controller) (data w) (Safety.body w) :=
    Machine.load (Stacks.bottom b) (Safety.large w)
  obtain ⟨l,c,t,h⟩ := Safety.beginAt w
  exact ⟨_,t,_,l,Future.historyReady bank p z,m.shift k
    ⟨fun _ a => ⟨_,move7 b g a⟩,fun _ a => ⟨_,move8 b g a⟩⟩,c,h,rfl⟩

end Fixed50.Protocol

namespace Fixed50.TurnCost
open Bare Relay Physical
open Fixed50.Protocol (At)
open Fixed50.Future (Silent)
open Fixed50.Price (amount Journey added)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

variable {s u : Config} {i : Line} {a b t : List Line} {j : Nat}
  {x : Tree} {r : List Tree} {js : List Nat}
variable (bank : _root_.Fixed50.Simulation.Laws)
include bank

theorem skipUsing (cut : rows = a ++ b ++ t) (g : Silent s a) (f : Silent s b)
    (h : At (b++t) s r x) :
    ∃ n y, waste b ≤ n ∧ Beacon.Trace n x y ∧ At t s r y := by
  induction b generalizing a x with
  | nil => exact ⟨0,x,Nat.le_refl _,.nil _,h⟩
  | cons i b ih =>
    have pos : rows = a ++ i::(b++t) := by simpa [List.append_assoc] using cut
    have off := f i (by simp)
    obtain ⟨n,_,p,tr,v⟩ := Protocol.lineUsing bank pos g h (.miss off)
    have next : rows = (a++[i]) ++ b ++ t := by simpa [List.append_assoc] using pos
    have before : Silent s (a++[i]) := by
      intro j m
      rcases List.mem_append.mp m with u|u
      · exact g j u
      · exact (List.mem_singleton.mp u).symm ▸ off
    obtain ⟨m,y,k,w,u⟩ := ih next before (fun j e => f j (List.mem_cons_of_mem _ e)) v
    exact ⟨n+m,y,by simpa [waste] using Nat.add_le_add p k,tr.comp w,u⟩

theorem advanceUsing (h : At rows s r x) (g : step s = some (j,u)) :
    ∃ (n : Nat) (y : Tree) (w : List Tree), 26 + 28*r.length + extra j ≤ n ∧
      w.length = added j+r.length ∧ Beacon.Trace n x y ∧ At rows u w y := by
  obtain ⟨a,b,t,e,es,d,f,k,v,l,rfl,rfl⟩ := Fixed50.first g
  have pos : rows = ([] ++ a) ++ b::t := d
  have z : At (a ++ b::t) s r x := d ▸ h
  obtain ⟨m,_,p,tr,atRow⟩ := skipUsing bank pos (fun _ q => by cases q) f z
  obtain ⟨n,y,q,w,c⟩ := Protocol.lineUsing bank d f atRow (.hit k v l)
  have mem : b ∈ rows := by rw [d];simp
  exact ⟨m+n,y,Trial.issued b++r,by rw [found d];omega,
    by rw [List.length_append,Price.layer mem],tr.comp w,c⟩

theorem durationUsing (g : Journey s js u) (h : At rows s r x) :
    ∃ n y w, amount r.length js + overhead js ≤ n ∧ Beacon.Trace n x y ∧ At rows u w y := by
  induction g generalizing r x with
  | nil => exact ⟨0,x,r,by simp [amount,Price.residence,overhead],.nil _,h⟩
  | cons a _ ih =>
    obtain ⟨n,y,t,b,l,e,z⟩ := advanceUsing bank h a
    obtain ⟨m,v,w,c,d,j⟩ := ih z
    rw [l] at c
    refine ⟨n+m,v,w,?_,e.comp d,j⟩
    rw [Price.unfoldCost]
    simp only [overhead,List.map_cons,List.sum_cons] at c ⊢
    omega

theorem terminalUsing {a : Rows.State} (h : At rows (.run a) r x) (g : a.pc = .stop) :
    ∃ n y, waste rows ≤ n ∧ Beacon.Trace n x y ∧ Beacon.Goal y a.out := by
  have k : rows = ([] ++ rows) ++ [] := by simp
  have v : At (rows++[]) (.run a) r x := by simpa using h
  obtain ⟨n,y,p,tr,z,l,_,_,log,_,rfl⟩ :=
    skipUsing bank k (fun _ e => by cases e) (Simulation.disabled g) v
  exact ⟨n,_,p,tr,Start.finish .balanced z log⟩

end Fixed50.TurnCost

namespace Fixed50.EndCost
open Bare Bare.Tree Relay Physical
open Fixed50.Price (amount Journey depth gain)
open Fixed50.TurnCost (waste overhead)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

variable {s u : Config} {js : List Nat} {n i : Nat} {p z : Word}
variable (bank : _root_.Fixed50.Simulation.Laws)
include bank

theorem closeUsing {a : Rows.State} (j : Journey (start p z) js (.run a)) (d : a.pc = .stop)
    (sig : signal (seed (channel p z)) i) :
    13 + bill (depth (channel p z)) js + waste rows ≤ i := by
  obtain ⟨x,e,on⟩ := sig
  obtain ⟨_,boot,t⟩ := Protocol.startAtUsing bank p z
  obtain ⟨m,y,r,b,run,u⟩ := TurnCost.durationUsing bank j t
  rw [Price.initialMass] at b
  obtain ⟨k,v,f,finish,_,l,_,endPath⟩ := TurnCost.terminalUsing bank u d
  have tr := (boot.comp run).comp (finish.comp endPath)
  have ar := Beacon.high (Beacon.suffixOn (a:=OutputGuard.J) (by decide) l)
  have g := BinaryShell.liftTrace controller (Safety.body (channel p z)) tr ar
  have lifted := Boot.liftTrace g (Nat.le_trans ar (Nat.le_succ _))
  have before := e.elim (Beacon.pull _ _ on).mp id
  have le : _ ≤ i := Nat.le_of_not_gt (fun t => lifted.before t before on)
  unfold bill
  omega

theorem paidUsing (q : Fin n) (M : ROM.Machine n)
    (sig : signal (atInput q M z) i) :
    let p := file q M
    ∃ (js : List Nat) (a : Rows.State), 2 ≤ js.length ∧ a.pc = Rows.Pc.stop ∧
      Journey (scan p z) js (.run a) ∧
      13 + bill (depth (channel p z)) (preamble p ++ js) + waste rows ≤ i := by
  have r : BinaryLift.Source (atInput q M z) (LogProof.Result (M false) (Contract.input q z)) :=
    Simulation.source bank q M z
  have ok : ∃ w, LogProof.Result (M false) (Contract.input q z) w := by
    by_contra f
    obtain ⟨_,_,gt,tr,_⟩ := r.divergence f i
    obtain ⟨x,h,g⟩ := sig
    exact tr.before gt (h.elim (Beacon.pull _ _ g).mp id) g
  obtain ⟨w,f⟩ := ok
  obtain ⟨js,b,k,d,_,t⟩ := report ((Cycle.graph q M [] z w).mp f)
  have tail : Journey (scan (file q M) z) js (.run b) := t
  have u := ExactMemory.join (Price.quiet (loading (file q M) z).1) tail
  exact ⟨js,b,k,d,tail,closeUsing bank u d sig⟩

end Fixed50.EndCost

namespace Fixed50.FullCharge
open Bare Relay Physical
open Fixed50.Price (amount added gain Journey)
open Fixed50.TurnCost (extra overhead waste)
open Fixed50.EndCost (bill signal)
open Fixed50.Surcharge (ones)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

variable {s u : Config} {i j n : Nat} {js : List Nat} {z : Word}
variable (bank : _root_.Fixed50.Simulation.Laws)
include bank

theorem validUsing (q : Fin n) (M : ROM.Machine n)
    (sig : signal (atInput q M z) i) : lower (file q M) z ≤ i := by
  obtain ⟨js,a,k,_,g,d⟩ := EndCost.paidUsing bank q M sig
  rw [append,loading,afterLoad] at d
  let h := 681 + 368*(file q M).length + 10*z.length
  have t := Nat.le_trans (Nat.mul_le_mul_right (81+28*h) k) (minimum h g)
  have f := Surcharge.restore.2
  have w := Surcharge.stop
  unfold lower
  dsimp only [h] at t
  omega

theorem standardUsing (q : Fin n) (T : Tape.TM n) (x : Word)
    (sig : signal (Result.tree (file q (Blocks.twin T)) x) i) :
    lower (file q (Blocks.twin T)) (Standard.input x) ≤ i :=
  validUsing bank q (Blocks.twin T) sig

end Fixed50.FullCharge

namespace Fixed50.Quadratic
open Bare Relay Physical
open Fixed50.Price (Journey gain depth added)
open Fixed50.EndCost (bill signal)
open Fixed50.TurnCost (extra waste)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {s u : Config} {js : List Nat} {n i k : Nat} {p z : Word}
variable (bank : _root_.Fixed50.Simulation.Laws)
include bank

theorem invoiceUsing {a : Rows.State} (g : Journey (scan p z) js (.run a))
    (d : a.pc = Rows.Pc.stop) (f : signal (seed (channel p z)) i) :
    fixed p z + charge (reserve p z) js.length ≤ i ∧
      79*js.length ≤ gain js ∧ a.out.length ≤ js.length := by
  have h := EndCost.closeUsing bank (ExactMemory.join (Price.quiet (loading p z).1) g) d f
  rw [FullCharge.append,FullCharge.loading,FullCharge.afterLoad] at h
  have o : 681 + 368*p.length + 10*z.length = reserve p z + 3 := by
    unfold reserve
    omega
  rw [o] at h
  obtain ⟨a₁,a₂,a₃⟩ := path (reserve p z) g
  have j := Surcharge.restore.2
  have m := Surcharge.stop
  change a.out.length ≤ 0 + js.length at a₂
  unfold fixed
  exact ⟨by omega,a₁,by omega⟩

end Fixed50.Quadratic

namespace Fixed50.SourceClock
open Bare Relay Physical
open Relay.Decision (St)
open Fixed50.Price (Journey gain)
open Fixed50.Quadratic (fixed reserve charge)
open Fixed50.EndCost (signal)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192

variable {n k i : Nat} {q : Fin n} {T : Tape.TM n} {M : ROM.Machine n}
  {c : Tape.Cfg n} {w z : Word} {a b : St}
variable (bank : _root_.Fixed50.Simulation.Laws)
include bank

theorem costUsing (q : Fin n) (M : ROM.Machine n) (h : LogProof.Result (M false) (Contract.input q z) w)
    (f : signal (atInput q M z) i) :
    let p := file q M
    ∃ (k : Nat) (js : List Nat) (a : Rows.State),
      First (M false) (Contract.input q z) k w ∧
      Journey (scan p z) js (.run a) ∧ a.pc = Rows.Pc.stop ∧ a.out = w ∧
      2*(k+1)+w.length ≤ js.length ∧ 79*js.length ≤ gain js ∧
      fixed p z + charge (reserve p z) js.length ≤ i := by
  obtain ⟨k,js,a,t,m,d,e,j⟩ := clock (Cycle.init q M [] z) ((Cycle.graph q M [] z w).mp h)
  have tail : Journey (scan (file q M) z) js (.run a) := j
  obtain ⟨p,v,_⟩ := Quadratic.invoiceUsing bank tail d f
  exact ⟨k,js,a,t,tail,d,e,m,v,p⟩

end Fixed50.SourceClock

namespace Fixed50.TimedRoot
open Bare Relay Physical
open Nat.Partrec (Code)
open Growth (leaves)
open Fixed50.Result (tree)
open Fixed50.Index (interpreter frame)
open Fixed50.LeafBound (Account debt)
open Fixed50.Observable (bits bitAt state Event)
open Fixed50.Surcharge (ones)
open Fixed50.FullCharge (lower)
open Fixed50.SameAnswer (MatchAt)
open Fixed50.WordRoot (Program)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12288

variable {n : Nat} {q : Fin n} {T : Tape.TM n} {f : Word →. Word}
variable (bank : _root_.Fixed50.Simulation.Laws)
include bank

theorem runUsing (s : Program q T f) (x : Word) :
    Run (file q (Blocks.twin T)) x (f x) := by
  let p := file q (Blocks.twin T)
  let a := tree p x
  have c := Transcript.joint bank s x
  have init : leaves a = mass p x := LeafBound.atSeed _
  refine ⟨c,init,?_,?_⟩
  · intro y j h
    have e := (Observable.readAt _ _).mp (h.2.1 j (Nat.le_refl j)).1
    have sig : EndCost.signal a j :=
      ⟨_,Or.inl (Observable.trajectory c.live j).1,e.1⟩
    have b : lower p (Standard.input x) ≤ j := FullCharge.standardUsing bank q T x sig
    obtain ⟨d,k,u⟩ := LeafBound.validation c.live h
    have g : mass p x + 2*lower p (Standard.input x) ≤
        leaves (state a j) + ones (bits a j) := by
      rw [← init]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 b) _) d
    exact ⟨b,g,k,u,LeafBound.success c.live h⟩
  · intro h
    have e := (s.decoded x).divergence h
    exact ⟨e,LeafBound.divergent c.live e⟩

end
end Fixed50.TimedRoot

namespace Fixed50.TimeScale
open Bare Relay Physical
open Nat.Partrec (Code)
open Growth (leaves)
open Fixed50.Result (tree)
open Fixed50.Index (interpreter frame)
open Fixed50.Observable (state Event bits)
open Fixed50.EndCost (signal)
open Fixed50.Surcharge (ones)
open Fixed50.Quadratic (charge reserve)
open Fixed50.Price (gain Journey)
noncomputable section
set_option maxHeartbeats 2150000
set_option maxRecDepth 8192

variable {n : Nat} {q : Fin n} {T : Tape.TM n} {f : Word →. Word}
  {a : Tree} {x y : Word} {k j : Nat}
variable (bank : _root_.Fixed50.Simulation.Laws)
include bank

theorem stampUsing (s : WordRoot.Program q T f) (h : y ∈ f x) : ∃ k j, Stamp q T x y k j := by
  let p := file q (Blocks.twin T)
  let a := tree p x
  let z := Standard.input x
  have c := (s.decoded x).active
  obtain ⟨j,e,_⟩ := (s.decoded x).success y h
  have l := threshold c e
  have r := (s.source x (LinearBridge.literal y)).mpr ⟨y,h,rfl⟩
  obtain ⟨k,js,u,d,g,b,w,v,m,t⟩ := SourceClock.costUsing bank q (Blocks.twin T)
    (z:=z) (w:=LinearBridge.literal y) r ((l j).mpr (Nat.le_refl j))
  rw [← LinearBridge.substitution,LinearBridge.linear] at v
  have bnd : price p x k y ≤ j :=
    Nat.le_trans (Nat.add_le_add_left (Quadratic.mono (reserve p z) v) _) t
  refine ⟨k,j,d,e,l,⟨js,u,g,b,w,v,m,t⟩,bnd,?_⟩
  have z₀ : leaves a = TimedRoot.mass p x := LeafBound.atSeed _
  change TimedRoot.mass p x + 2*price p x k y ≤ leaves (state a j) + ones (bits a j)
  rw [← z₀]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 bnd) _)
    (LeafBound.validation c e).1

theorem inputUsing (s : WordRoot.Program q T f) (x : Word) : AtInput q T x (f x) := by
  refine ⟨TimedRoot.runUsing bank s x,fun y => ⟨stampUsing bank s,?_⟩⟩
  rintro ⟨_,j,h⟩
  exact ((s.decoded x).unrestricted y).mpr
    ⟨_,Free.path (Observable.trajectory (s.decoded x).active j).1,
      (h.validation.2.1 j (Nat.le_refl _)).1⟩

end
end Fixed50.TimeScale

#print axioms Fixed50.Future.closedHistory
#print axioms Fixed50.Future.historyReady
#print axioms Fixed50.Protocol.lineUsing
#print axioms Fixed50.EndCost.closeUsing
#print axioms Fixed50.FullCharge.standardUsing
#print axioms Fixed50.Quadratic.invoiceUsing
#print axioms Fixed50.SourceClock.costUsing
#print axioms Fixed50.TimeScale.stampUsing
#print axioms Fixed50.TimeScale.inputUsing
