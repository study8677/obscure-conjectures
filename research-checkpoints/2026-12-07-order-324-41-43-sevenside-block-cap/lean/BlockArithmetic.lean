import Init.Omega
namespace BlockArithmetic

theorem triangleConstant : (43^3+2*43^2+41*43 : Int)
    -85*(43^2+43)+1944*43-6480+20=1280 := by decide

theorem triangleLower (T k : Int) (hk : 0≤k) (h : 2*T=1280+2*k) : T≥640 := by omega

theorem lowBlock (r q : Int) (hq : 33≤q) (hr : 2≤r) : 5+q*r>41 := by
  have h : 33*2≤q*r := Int.mul_le_mul hq hr (by decide) (by omega)
  omega

theorem triangleUpper (T q : Int) (hq : 34≤q) (h : T≤903-8*(q-1)) : T≤639 := by omega

theorem threeDegreeCase : (33*3 : Nat)>7*14 ∧ 903-8*(33-1)<640+15+3-2 := by decide

theorem degree36 : (9*36-152 : Nat)=172 := by decide

#print axioms triangleConstant
#print axioms triangleLower
#print axioms lowBlock
#print axioms triangleUpper
#print axioms threeDegreeCase
#print axioms degree36
end BlockArithmetic
