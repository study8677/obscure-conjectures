import Lean
namespace KSevenStars
theorem bOne11 : 25*(3*21)>41*36 := by decide
theorem bOne13 : 23^2*21>41*9*28 := by decide
theorem starSaturated : 81*(8*21)>3*41*64 := by decide
theorem fiveStars :
    (1239*105 + 1067*35 + 4*1261*30 : Nat) > 6*52500 := by decide
theorem sevenStars : (2*1239+7*679 : Nat)>6*1000 := by decide
#print axioms bOne11
#print axioms bOne13
#print axioms starSaturated
#print axioms fiveStars
#print axioms sevenStars
end KSevenStars
