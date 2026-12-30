import ArticleBits

namespace ArticleBypass
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleCoords ArticleDisplace ArticleSquare ArticleLane
open ArticleProducer ArticleDispatchEntry
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192
noncomputable section

open ArticleBits

structure Skip (p f : Ray) (start run stop : Label) : Prop where
  stopHere : ∀ i, p i=false → Trip f start (8*i+5) f stop (8*(i+1)+5)
  header : ∀ i, p i=true → Trip f start (8*i+5) f run (8*(i+5)+5)
  last : ∀ i, p i=false → Trip f run (8*i+5) f stop (8*(i+1)+5)
  inc : ∀ i, p i=true → Trip f run (8*i+5) f run (8*(i+1)+5)

variable {n : Nat} {p f : Ray} {start run stop : Label} {i : Nat}

theorem Skip.unary (cert : Skip p f start run stop) (k : Nat)
    (seg : Has p i (List.replicate k true ++ [false])) :
    Trip f run (8*i+5) f stop (8*(i+k+1)+5) := by
  induction k generalizing i with
  | zero => exact cert.last i seg.head
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append] at seg
    rw [show i+(k+1)=i+1+k by omega]
    exact (cert.inc i seg.head).trans (ih seg.rest)

theorem Skip.record (cert : Skip p f start run stop) (a : Option (Action n))
    (seg : Has p i (ArticleProducer.record a)) :
    Trip f start (8*i+5) f stop (8*(i+(ArticleProducer.record a).length)+5) := by
  cases a with
  | none => exact cert.stopHere i seg.head
  | some a =>
    simp only [ArticleProducer.record,List.cons_append,List.nil_append] at seg
    rw [show i+(ArticleProducer.record (some a)).length=i+5+a.dest.val+1 by
      simp [ArticleProducer.record];omega]
    exact (cert.header i seg.head).trans (cert.unary a.dest.val seg.rest.rest.rest.rest.rest)

def seek (d : Bool) : Label := if d then 495 else 497
def runTo (d : Bool) : Label := if d then 385 else 442
def exitTo (d : Bool) : Label := if d then 477 else 495

variable (h t u p j v : Ray)
theorem readStop (i : Nat) (e : p i=false) :
    Trip (grid off h t off p j v) 387 (8*i+5) (grid off h t off p j v) 285 (8*(i+1)+5) := by
  refine sameTo (d:=false) (k:=7) (m:=76) (by intro z; cases z) (by change 8*i+5+8 = _; omega) ?_ ?_
  · rw [lane5,e]
    decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t off p j v) (8*i+5+3)=false; rw [show 8*i+5+3=8*(i+1) by omega,lane0]; simp [hot]),
      (fun _ => by change (grid off h t off p j v) (8*i+5+4)=false; rw [show 8*i+5+4=8*(i+1)+1 by omega,lane1]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t off p j v) (8*i+5+7)=false; rw [show 8*i+5+7=8*(i+1)+4 by omega,lane4]; rfl),trivial⟩

theorem readHeader (i : Nat) (e : p i=true) :
    Trip (grid off h t off p j v) 387 (8*i+5) (grid off h t off p j v) 523 (8*(i+5)+5) := by
  refine sameTo (d:=false) (k:=39) (m:=327697583180) (by intro z; cases z) (by change 8*i+5+40 = _; omega) ?_ ?_
  · rw [lane5,e]
    decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t off p j v) (8*i+5+3)=false; rw [show 8*i+5+3=8*(i+1) by omega,lane0]; simp [hot]),
      (fun _ => by change (grid off h t off p j v) (8*i+5+4)=false; rw [show 8*i+5+4=8*(i+1)+1 by omega,lane1]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t off p j v) (8*i+5+7)=false; rw [show 8*i+5+7=8*(i+1)+4 by omega,lane4]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t off p j v) (8*i+5+11)=false; rw [show 8*i+5+11=8*(i+2) by omega,lane0]; simp [hot]),
      (fun _ => by change (grid off h t off p j v) (8*i+5+12)=false; rw [show 8*i+5+12=8*(i+2)+1 by omega,lane1]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t off p j v) (8*i+5+15)=false; rw [show 8*i+5+15=8*(i+2)+4 by omega,lane4]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t off p j v) (8*i+5+19)=false; rw [show 8*i+5+19=8*(i+3) by omega,lane0]; simp [hot]),
      (fun _ => by change (grid off h t off p j v) (8*i+5+20)=false; rw [show 8*i+5+20=8*(i+3)+1 by omega,lane1]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t off p j v) (8*i+5+23)=false; rw [show 8*i+5+23=8*(i+3)+4 by omega,lane4]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t off p j v) (8*i+5+27)=false; rw [show 8*i+5+27=8*(i+4) by omega,lane0]; simp [hot]),
      (fun _ => by change (grid off h t off p j v) (8*i+5+28)=false; rw [show 8*i+5+28=8*(i+4)+1 by omega,lane1]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t off p j v) (8*i+5+31)=false; rw [show 8*i+5+31=8*(i+4)+4 by omega,lane4]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t off p j v) (8*i+5+35)=false; rw [show 8*i+5+35=8*(i+5) by omega,lane0]; simp [hot]),
      (fun _ => by change (grid off h t off p j v) (8*i+5+36)=false; rw [show 8*i+5+36=8*(i+5)+1 by omega,lane1]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t off p j v) (8*i+5+39)=false; rw [show 8*i+5+39=8*(i+5)+4 by omega,lane4]; rfl),trivial⟩

theorem readLast (i : Nat) (e : p i=false) :
    Trip (grid off h t off p j v) 523 (8*i+5) (grid off h t off p j v) 285 (8*(i+1)+5) := by
  refine sameTo (d:=false) (k:=7) (m:=76) (by intro z; cases z) (by change 8*i+5+8 = _; omega) ?_ ?_
  · rw [lane5,e]
    decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t off p j v) (8*i+5+3)=false; rw [show 8*i+5+3=8*(i+1) by omega,lane0]; simp [hot]),
      (fun _ => by change (grid off h t off p j v) (8*i+5+4)=false; rw [show 8*i+5+4=8*(i+1)+1 by omega,lane1]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t off p j v) (8*i+5+7)=false; rw [show 8*i+5+7=8*(i+1)+4 by omega,lane4]; rfl),trivial⟩

theorem readMore (i : Nat) (e : p i=true) :
    Trip (grid off h t off p j v) 523 (8*i+5) (grid off h t off p j v) 523 (8*(i+1)+5) := by
  refine sameTo (d:=false) (k:=7) (m:=76) (by intro z; cases z) (by change 8*i+5+8 = _; omega) ?_ ?_
  · rw [lane5,e]
    decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t off p j v) (8*i+5+3)=false; rw [show 8*i+5+3=8*(i+1) by omega,lane0]; simp [hot]),
      (fun _ => by change (grid off h t off p j v) (8*i+5+4)=false; rw [show 8*i+5+4=8*(i+1)+1 by omega,lane1]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t off p j v) (8*i+5+7)=false; rw [show 8*i+5+7=8*(i+1)+4 by omega,lane4]; rfl),trivial⟩

theorem readCert : Skip p (grid off h t off p j v) 387 523 285 :=
  ⟨readStop h t p j v,
   readHeader h t p j v,
   readLast h t p j v,
   readMore h t p j v⟩

theorem countStop (d : Bool) (i : Nat) (e : p i=false) :
    Trip (grid off h t u p j v) (seek d) (8*i+5) (grid off h t u p j v) (exitTo d) (8*(i+1)+5) := by
  refine sameTo (d:=false) (k:=7) (m:=12) (by intro z; cases z) (by change 8*i+5+8 = _; omega) ?_ ?_
  · rw [lane5,e]
    cases d <;> decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t u p j v) (8*i+5+3)=false; rw [show 8*i+5+3=8*(i+1) by omega,lane0]; simp [hot]),
      (fun _ => by change (grid off h t u p j v) (8*i+5+4)=false; rw [show 8*i+5+4=8*(i+1)+1 by omega,lane1]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),trivial⟩

theorem countHeader (d : Bool) (i : Nat) (e : p i=true) :
    Trip (grid off h t u p j v) (seek d) (8*i+5) (grid off h t u p j v) (runTo d) (8*(i+5)+5) := by
  refine sameTo (d:=false) (k:=39) (m:=51741723660) (by intro z; cases z) (by change 8*i+5+40 = _; omega) ?_ ?_
  · rw [lane5,e]
    cases d <;> decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t u p j v) (8*i+5+3)=false; rw [show 8*i+5+3=8*(i+1) by omega,lane0]; simp [hot]),
      (fun _ => by change (grid off h t u p j v) (8*i+5+4)=false; rw [show 8*i+5+4=8*(i+1)+1 by omega,lane1]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t u p j v) (8*i+5+11)=false; rw [show 8*i+5+11=8*(i+2) by omega,lane0]; simp [hot]),
      (fun _ => by change (grid off h t u p j v) (8*i+5+12)=false; rw [show 8*i+5+12=8*(i+2)+1 by omega,lane1]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t u p j v) (8*i+5+19)=false; rw [show 8*i+5+19=8*(i+3) by omega,lane0]; simp [hot]),
      (fun _ => by change (grid off h t u p j v) (8*i+5+20)=false; rw [show 8*i+5+20=8*(i+3)+1 by omega,lane1]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t u p j v) (8*i+5+27)=false; rw [show 8*i+5+27=8*(i+4) by omega,lane0]; simp [hot]),
      (fun _ => by change (grid off h t u p j v) (8*i+5+28)=false; rw [show 8*i+5+28=8*(i+4)+1 by omega,lane1]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t u p j v) (8*i+5+35)=false; rw [show 8*i+5+35=8*(i+5) by omega,lane0]; simp [hot]),
      (fun _ => by change (grid off h t u p j v) (8*i+5+36)=false; rw [show 8*i+5+36=8*(i+5)+1 by omega,lane1]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),trivial⟩

theorem countLast (d : Bool) (i : Nat) (e : p i=false) :
    Trip (grid off h t u p j v) (runTo d) (8*i+5) (grid off h t u p j v) (exitTo d) (8*(i+1)+5) := by
  refine sameTo (d:=false) (k:=7) (m:=12) (by intro z; cases z) (by change 8*i+5+8 = _; omega) ?_ ?_
  · rw [lane5,e]
    cases d <;> decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t u p j v) (8*i+5+3)=false; rw [show 8*i+5+3=8*(i+1) by omega,lane0]; simp [hot]),
      (fun _ => by change (grid off h t u p j v) (8*i+5+4)=false; rw [show 8*i+5+4=8*(i+1)+1 by omega,lane1]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),trivial⟩

theorem countMore (d : Bool) (i : Nat) (e : p i=true) :
    Trip (grid off h t u p j v) (runTo d) (8*i+5) (grid off h t u p j v) (runTo d) (8*(i+1)+5) := by
  refine sameTo (d:=false) (k:=7) (m:=12) (by intro z; cases z) (by change 8*i+5+8 = _; omega) ?_ ?_
  · rw [lane5,e]
    cases d <;> decide +kernel
  · exact ⟨(fun h => nomatch h),
      (fun h => nomatch h),
      (fun _ => by change (grid off h t u p j v) (8*i+5+3)=false; rw [show 8*i+5+3=8*(i+1) by omega,lane0]; simp [hot]),
      (fun _ => by change (grid off h t u p j v) (8*i+5+4)=false; rw [show 8*i+5+4=8*(i+1)+1 by omega,lane1]; rfl),
      (fun h => nomatch h),
      (fun h => nomatch h),
      (fun h => nomatch h),trivial⟩

theorem countCert (d : Bool) : Skip p (grid off h t u p j v) (seek d) (runTo d) (exitTo d) :=
  ⟨countStop h t u p j v d,
   countHeader h t u p j v d,
   countLast h t u p j v d,
   countMore h t u p j v d⟩

end
end ArticleBypass
#print axioms ArticleBypass.Skip.record
#print axioms ArticleBypass.readCert
#print axioms ArticleBypass.countCert
