import F50Chain

/- No closed computation of the bank enters this proof. The seven inputs have
   independent derivations. In particular neither bank nor pass assumes that
   there exists a computation of any program. -/
namespace Fixed50.Chain
open Bare Relay Physical

theorem splice
    (unroll : ∀ w, seed w=outer (w.foldr bit Z))
    (size : ∀ w, SizeH.nodes (seed w)=1315029+648*w.length ∧ height (seed w)=4317+30*w.length)
    (start : Boundaries.Questions .load Initial.headPart Initial.toLane)
    (paid : Relay.Grid.All Grid.Paid 47)
    (src : Source)
    (bridge : Link.Ready → Link.PaidAll → Simulation.Laws)
    (pass : Simulation.Laws → Transfer) : Claim :=
  compose (fun w => ⟨unroll w,size w⟩) src (pass (bridge start paid))

#print axioms Fixed50.Chain.splice
end Fixed50.Chain
