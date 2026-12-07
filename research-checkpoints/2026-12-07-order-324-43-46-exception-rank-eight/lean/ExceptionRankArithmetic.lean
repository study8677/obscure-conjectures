import Init.Omega

namespace ExceptionRankArithmetic

theorem hyperplane_degree_cap (degree candidates : Nat)
    (h : 2*degree ≤ candidates) (cap : candidates ≤ 44) : degree ≤ 22 := by omega

theorem eight_needed (degree : Nat) (h : 24 ≤ degree) (cap : degree ≤ 22) :
    False := by omega

theorem one_exception (r k : Nat) (h : 31 ≤ r) (budget : r + 8*k ≤ 44) :
    k ≤ 1 := by omega

theorem with_exception (r n : Nat) (nmin : 266 ≤ n) (bound : 2*n+84≤19*r)
    (budget : r+8≤44) : 33≤r ∧ r≤36 := by omega

theorem without_exception (r : Nat) (bound : 2*302+84≤19*r) :
    37≤r := by omega

#print axioms hyperplane_degree_cap
#print axioms eight_needed
#print axioms one_exception
#print axioms with_exception
#print axioms without_exception
end ExceptionRankArithmetic
