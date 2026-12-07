import Lean
namespace EightSites32
theorem smallB (b : Nat) (h : b≤5) : 220+8*(b-1)<255 := by omega
theorem oneOutside (h f : Int) (pos : 1≤h) (slots : f+h≤5)
    (odd : h%2=1) (triangles : 255≤250+3*f-6*h) : h=1 ∧ f=4 := by omega
theorem signGap : 25*112>155*16 := by decide
theorem incidenceGap : 6*4>7*3 := by decide
theorem exactTriangles : 105+114+15+12+6+4=256 ∧ (488+22)/2=255 := by decide
#print axioms smallB
#print axioms oneOutside
#print axioms signGap
#print axioms incidenceGap
#print axioms exactTriangles
end EightSites32
