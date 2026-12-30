import ArticlePulse
import ArticleTransfer
/- One source of information, namely the measured increments.  The
   projection lemma cuts the open calculation at its actual step count.
   A continuation outside that calculation can be arbitrary. -/
namespace ArticleWindow
open Bare Relay Fixed50 ArticlePulse
open Contract (chain)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section

def pack (w : Word) : Nat := w.foldl (fun k b => k*2 + b.toNat) 0
def observe (w : Word) :=
  ArticlePulse.read w.length (pack (w.take 17).reverse) (fun i => w.getD i false)
def event (history : Word) := observe (history.reverse.take 53738)

theorem localRule {x y : Word} (h : x.reverse.take 53738=y.reverse.take 53738) :
    event x=event y := congrArg observe h

theorem startup {x : Word} (h : x.length<53738) : event x = .quiet := by
  have a : (x.reverse.take 53738).length < 53738 := by
    rw [List.length_take,List.length_reverse]
    exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) h
  simp only [event,observe,ArticlePulse.read,a,ite_true]

def signs (v : Slot → Bool) (xs : List Form) :=
  xs.map (fun x => !Arcs.odd v x)

theorem substRule {n i : Nat} {f a : Form} {xs : List Form}
    (proof : play n i f = some (a,xs)) (v : Env) (r : List Tree) (m : Nat) :
    let t := chain (erase v f) r
    let u := chain (erase v a) r
    orbit t n = some u ∧ LeftmostH.iter t n = some u ∧
    Witness.sample t (n+m) = signs (Arcs.par v) xs ++ Witness.sample u m := by
  obtain ⟨len,run⟩ := playSound proof v
  have tr := run.suffix r
  have hr := tr.run
  have e := Witness.physical tr m
  rw [List.length_map,len] at hr e
  refine ⟨hr.1,hr.2.1,?_⟩
  simpa only [signs,Witness.bits,List.map_map,Function.comp_def,Arcs.exactBit] using e

theorem cut {s t : Tree} {d : List Tree} (h : Trace s d t)
    {n i : Nat} {f a : Form} {xs : List Form}
    (proof : play n i f = some (a,xs)) (v : Env) (r : List Tree)
    (id : t=chain (erase v f) r) (law : Main.PhysicalLaw s) :
    event (Observable.bits s (d.length+n)) =
      event (Witness.bits d ++ signs (Arcs.par v) xs) := by
  have q := (substRule proof v r 0).2.2
  rw [Nat.add_zero,Witness.sample,List.append_nil] at q
  rw [← Observable.parities law,Witness.physical h,id,q]

theorem cutOnly {x w : Word} (length : 53738 ≤ w.length) :
    event (x ++ w) = event w := by
  apply localRule
  rw [List.reverse_append, List.take_append_of_le_length (by simpa using length)]

theorem fullWriter {s t : Tree} {d : List Tree} (h : Trace s d t)
    {n i : Nat} {f a : Form} {xs : List Form}
    (proof : play n i f = some (a,xs)) (v : Env) (r : List Tree)
    (id : t=chain (erase v f) r) (law : Main.PhysicalLaw s) (len : 53738 ≤ n) :
    event (Observable.bits s (d.length+n)) = event (signs (Arcs.par v) xs) := by
  apply Eq.trans (cut h proof v r id law)
  apply cutOnly
  rw [signs,List.length_map,(playSound proof v).1]
  exact len
end
end ArticleWindow
#print axioms ArticleWindow.localRule
#print axioms ArticleWindow.startup
#print axioms ArticleWindow.substRule
#print axioms ArticleWindow.cut
#print axioms ArticleWindow.fullWriter
