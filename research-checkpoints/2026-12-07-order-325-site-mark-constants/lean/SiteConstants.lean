import Lean
namespace SiteConstants
theorem lowerConstant (M D1 D2 n1 n2 k : Nat)
    (sum : D1+D2=M) (pair : D1+9≤M+n1+n2) (c : n1≤k ∧ n2≤k) :
    9≤D2+2*k := by omega
theorem noDuplicate (v : Nat) (h : v≥17) : 6*v>4*v+18 := by omega
theorem traceGap : (189*25-135*25-30*9)*125=216*25*25 := by decide
#print axioms lowerConstant
#print axioms noDuplicate
#print axioms traceGap
end SiteConstants
