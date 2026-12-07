import Init.Omega

namespace JointMarkArithmetic

theorem siteCount :
    (List.range 60).all (fun v => (List.range 4).all (fun m =>
      (m+5)*(v+26-(m+5))>4*(v+26))) = true := by decide

theorem largeBaseNorm (v m : Int) (hv : 26≤v) (hm : m≤4) :
    13*(v-m)≥11*v := by omega

theorem jointBudget (m : Int) (h : 11*m≤4*13) : m≤4 := by omega

theorem contrastCount (a b q : Int) (h : 2+(a-1)+(b-1)+q≥9*2) :
    q≥18-a-b := by omega

theorem starBudget (m : Int) (h : 8*m≤4*152) : m≤76 := by omega

#print axioms siteCount
#print axioms largeBaseNorm
#print axioms jointBudget
#print axioms contrastCount
#print axioms starBudget
end JointMarkArithmetic
