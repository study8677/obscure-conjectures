import Init.Omega

namespace SideEightArithmetic

theorem projection_trace_impossible (s : Int) (hs : 22≤s)
    (h : 13*(49-s-8) ≤ 784-15*s-30*8) : False := by omega

theorem minor_perturbation_bound :
    (27 : Nat)<30 ∧ 4*(2*30+1)<9*30 ∧ 100*(30+4)<121*30 := by decide

theorem pair_multiplicity (v : Int) (hv : 30≤v) :
    2*v <3*(v-4) := by omega

theorem above_thirteen : (29 : Nat) - 2*(8-1)>13 ∧ (8 : Nat)-1>6 := by decide

#print axioms projection_trace_impossible
#print axioms minor_perturbation_bound
#print axioms pair_multiplicity
#print axioms above_thirteen
end SideEightArithmetic
