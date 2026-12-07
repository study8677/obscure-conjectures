import Init.Omega

namespace SideNineArithmetic

theorem schur_small_hosts : 60*13+4*147+2*16*13<144*13 := by decide

theorem small_side_trace : (37*188+33*109 : Nat)>37*264 := by decide

theorem residual_integrality_bounds :
    (27 : Nat)<37 ∧ 4*(2*37+1)<9*37 ∧ 4*(37+4)<9*37 ∧ 4*6<37 := by decide

theorem mark_vectors :
    ([-2,-1,1,2] : List Int).filter (fun z => decide (5*(3-z)^2≤8)) = [2] := by decide

theorem two_mark_vectors :
    ((List.range 9).map (fun (n : Nat) => (n:Int)-4)).filter
      (fun z => decide (5*(3-z)^2≤4)) = [3] := by decide

theorem trace_contradiction (one two b : Int)
    (a : one=12) (m : 0≤b) (c : 270=188+one+two+2*b) :
    2*one+two<13*12 := by omega

#print axioms schur_small_hosts
#print axioms small_side_trace
#print axioms residual_integrality_bounds
#print axioms mark_vectors
#print axioms two_mark_vectors
#print axioms trace_contradiction
end SideNineArithmetic
