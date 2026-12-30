import Native47
namespace Return47
open Head45 Head45.Term
set_option maxHeartbeats 8000000
def Closed : Term → Prop
  | S => True
  | atom _ => False
  | ap f x => Closed f ∧ Closed x
theorem initClosed {c : Term} (hc : Closed c) (n : Nat) : Closed (init c n) := by
  induction n with
  | zero => simp [init,install,Closed,o,f0,T,t,hc]
  | succ n ih => simp [init,install,Closed,o,f0,row,delta,ih]
theorem callClosed {c a p b : Term} (hc : Closed c) (ha : Closed a) (hp : Closed p)
    (hb : Closed b) (m : Nat) : Closed (call c a p b m) := by
  simp [call,cell,delta,build,rows,install,Closed,w,s,t,T,d,pack,o,f0,special,
    pop,n0,call1,ha,hp,hb,initClosed hc]
theorem codeClosed {b : Term} (hb : Closed b) (c : Prog) : Closed (code b c) := by
  induction c with
  | sub m c a p ih ia ip => exact callClosed ih ia ip hb m
  | _ => simp_all [code,minus,dec,test,inc,stop,cell,delta,guard,plain,nextZero,
            peek,emit,pop,row,rows,install,Closed,w,t,T,pack,o,j,f0,n0]
theorem compiledClosed {a p b y : Term} (ha : Closed a) (hp : Closed p)
    (hb : Closed b) (hy : Closed y) (m : Nat) (c : Prog) :
    Closed (call (code b c) a p b m ⬝ t y) :=
  ⟨callClosed (codeClosed hb c) ha hp hb m,⟨⟨True.intro,True.intro⟩,hy⟩⟩
#print axioms compiledClosed
end Return47
