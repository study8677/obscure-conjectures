import Init.Omega
namespace SphericalRankArithmetic

theorem dimensions : 5*(5+3)/2=20 ∧ 6*(6+3)/2=27 ∧ 7*(7+3)/2=35 := by decide
theorem discriminants : (18^2-4*12*7 : Int) = -12 ∧
    (90^2-4*63*32 : Int)=36 ∧ (55^2-4*40*18 : Int)=145 := by decide
theorem squareInterval : 12^2<145 ∧ 145<13^2 ∧ 2*21<3*16 := by decide

#print axioms dimensions
#print axioms discriminants
#print axioms squareInterval
end SphericalRankArithmetic
