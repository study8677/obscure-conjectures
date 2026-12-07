import Init.Omega
namespace OddClosingArithmetic

theorem triangleConstant : (34^3+2*34^2+31*34 : Int)
    -66*(34^2+34)+1161*34-2916+9=697 := by decide

theorem highOdd (h T : Int) (he : 2*T=697+3*h) : h%2=1 := by omega

theorem pairedProducts (a b : Int) (h : 2*(a*b)+3*(a+b)≤425) :
    (2*a+3)*(2*b+3)≤859 := by
  have hm : (2*a+3)*(2*b+3)=4*(a*b)+6*(a+b)+9 := by
    simp only [Int.add_mul, Int.mul_add]
    have u : 2*a*(2*b)=4*(a*b) := calc
      _ = (2*2)*(a*b) := by ac_rfl
      _ = _ := rfl
    have v : 3*(2*b)=6*b := calc
      _ = (3*2)*b := by ac_rfl
      _ = _ := rfl
    have w : 2*a*3=6*a := calc
      _ = (2*3)*a := by ac_rfl
      _ = _ := rfl
    rw [u,v,w]
    omega
  omega

theorem sumParity (a N : Nat) (h : N%2=0) (ha : a%2=N%2) : a%2=0 := by omega

theorem hubLimit (d H A b : Int) (ha : 0≤A)
    (hl : 9*d-H≤b) (hu : b≤d*(36-d)-H-(d-10)*A) : d≤27 := by
  by_cases he:d≤27
  · exact he
  have hA : 0≤(d-10)*A := Int.mul_nonneg (by omega) ha
  have hD : d*(36-d)≤d*8 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  omega

theorem smallSide : (27*5 : Nat)<9*27-84 := by decide

#print axioms triangleConstant
#print axioms highOdd
#print axioms pairedProducts
#print axioms sumParity
#print axioms hubLimit
#print axioms smallSide
end OddClosingArithmetic
