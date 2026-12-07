import Init.Omega
namespace OddBaseEulerArithmetic

theorem missingDegree (d e : Nat) (hd : 8≤d) (h : 3*d≤2*e) : 12≤e := by omega
theorem positiveTriangles (t z : Nat) (hz : z≤2) (h : 3*t+z=6) : t=2 ∧ z=0 := by omega
theorem extreme :
    8*9+4*7=100 ∧ 6*5*4/2+2*7*6/2=102 ∧
    2*(102+10*10+45)<488+22 ∧ 2*(102+14*10+91)<684+22 := by decide

#print axioms missingDegree
#print axioms positiveTriangles
#print axioms extreme
end OddBaseEulerArithmetic
