import ArticleSpool
import ArticleSyntax
/- Full program loading. The empty payload then reaches the first
   consultation without writing a single payload digit. -/
namespace ArticleLoading
open Fixed50 Relay ArticleWalk ArticleDispatch ArticleBoot ArticleCounter ArticleLength
open ArticleMotion ArticleStream ArticleColumns ArticleSpool
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
noncomputable section

def cost (p i n : Nat) := (2*i+16*p+46)*n+34*n*n+4

theorem load (v : Word) (i : Nat) (b : Bool) (t x : Word) :
    Walk (startP v t.length i (b::(t++x))) (cost v.length i (t.length+1))
      (ArticleStream.channel 8 (booked (v++(b::t))) (i+26*(t.length+1)) x) := by
  induction t generalizing v i b with
  | nil =>
    rw [show cost v.length i (([] : Word).length+1)=2*i+16*v.length+84 by
      simp only [cost,List.length_nil,Nat.zero_add,Nat.mul_one]]
    exact ArticleSpool.last v i b x
  | cons j t ih =>
    have u := keepLoading v t.length i b (j::(t++x))
    have l := concat u (ih (v++[b]) (i+26) j)
    rw [List.append_assoc,List.length_append,List.length_singleton,
      show i+26+26*(t.length+1)=i+26*(t.length+1+1) by omega,
      show 2*i+16*v.length+80+cost (v.length+1) (i+26) (t.length+1) =
        cost v.length i (t.length+1+1) by
        simp only [cost,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc]; omega] at l
    exact l

def inputStage (v x : Word) :=
  ArticleStream.channel 8 (booked v) (52*v.length+59) x

theorem programLoaded (v x : Word) (ok : v≠[]) :
    Walk (Contract.input 0 (Single.z v x)) (120*v.length*v.length+312*v.length+125)
      (inputStage v x) := by
  obtain ⟨b,t,e⟩ : ∃ b t, v=b::t := by
    cases v with
    | nil => contradiction
    | cons b t => exact ⟨b,t,rfl⟩
  have eq : v.length=t.length+1 := by rw [e]; rfl
  have init := concat (parseLength v x) (ArticleColumns.first v x t.length eq)
  have p := load [] (26*v.length+59) b t x
  change Walk (startP [] t.length _ ((b::t)++x)) (cost 0 _ (t.length+1))
    (ArticleStream.channel 8 (booked (b::t)) _ x) at p
  rw [← e,← eq,show 26*v.length+59+26*v.length=52*v.length+59 by omega] at p
  have f := concat init p
  rw [show 34*v.length*v.length+148*v.length+118+3+cost 0 (26*v.length+59) v.length =
       120*v.length*v.length+312*v.length+125 by
       simp only [cost,Nat.mul_add,Nat.add_mul,Nat.mul_zero,Nat.zero_mul,Nat.mul_assoc]; omega] at f
  exact f

theorem launch (l r : Word) :
    Walk (position 11 (false::true::l) (true::r)) 10
      (position 96 l (true::true::true::r)) := by
  refine ArticleMotion.suffix (n:=8) _ 404 true false 1 0
    (show ArticleTable.check ⟨11,1,1,0,2,0,404⟩=true from by decide +kernel)
    (by simp [ArticleWalk.allowed]) ?_
  refine ArticleMotion.suffix (n:=6) _ 412 false true 1 1
    (show ArticleTable.check ⟨404,1,0,1,2,2,412⟩=true from by decide +kernel)
    (by exact ⟨fun _ => rfl,trivial⟩) ?_
  refine single 665 true false (show ArticleTable.slotMatches 412 1 1 0 665=true from by decide +kernel) ?_
  refine single 611 true false (show ArticleTable.slotMatches 665 0 1 0 611=true from by decide +kernel) ?_
  refine ArticleMotion.suffix (n:=2) _ 56 true true 1 0
    (show ArticleTable.check ⟨611,0,1,1,2,0,56⟩=true from by decide +kernel)
    (by simp [ArticleWalk.allowed]) ?_
  exact ArticleMotion.checked _ 96 true false 1 0
    (show ArticleTable.check ⟨56,1,1,0,2,0,96⟩=true from by decide +kernel)
    (by simp [ArticleWalk.allowed])

def cut (v : Word) :=
  position 96 ((cols v ++ z 6).drop 2)
    (true::true::true::(z (52*v.length+78) ++ [true,true]))

theorem emptyInput (v : Word) (ok : v≠[]) :
    Walk (Contract.input 0 (Single.z v [])) (120*v.length*v.length+416*v.length+290)
      (cut v) := by
  have a := programLoaded v [] ok
  have b := ArticleStream.ending (booked v) (52*v.length+59)
  have p := concat (concat a b) (launch ((cols v ++ z 6).drop 2)
    (z (52*v.length+78) ++ [true,true]))
  rw [show 120*v.length*v.length+312*v.length+125+(2*(52*v.length+59)+37)+10 =
     120*v.length*v.length+416*v.length+290 by omega] at p
  exact p

theorem sectionSeven :
    Walk (ArticleDispatch.boot ArticleSyntax.small []) 19386
      (cut (ArticleProducer.code ArticleSyntax.small)) := by
  have len : (ArticleProducer.code ArticleSyntax.small).length=11 := by rfl
  have p := emptyInput (ArticleProducer.code ArticleSyntax.small)
    (by intro h; rw [h] at len; contradiction)
  rw [len] at p
  exact p

end
end ArticleLoading
#print axioms ArticleLoading.load
#print axioms ArticleLoading.programLoaded
#print axioms ArticleLoading.emptyInput
#print axioms ArticleLoading.sectionSeven
