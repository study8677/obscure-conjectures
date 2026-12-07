import Lean
namespace RankTenGlobal

theorem defect (a b h U : Nat) (negCap : b≤5)
    (positivePairs : 3*a≤2*U) (unchargedPairs : 3*h+2*b≤2*U) :
    a+3*b+2*h≤2*U+8 := by
  omega

theorem noComponent (M a b h U : Nat) (row : 35≤M) (negCap : b≤5)
    (positivePairs : 3*a≤2*U) (unchargedPairs : 3*h+2*b≤2*U)
    (coordinateSum : 5*M+2*U≤150+a+3*b+2*h) : False := by
  have gap := defect a b h U negCap positivePairs unchargedPairs
  omega

#print axioms defect
#print axioms noComponent
end RankTenGlobal
