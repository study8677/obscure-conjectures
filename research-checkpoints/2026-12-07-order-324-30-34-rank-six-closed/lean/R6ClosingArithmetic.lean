import Init.Omega
namespace R6ClosingArithmetic

theorem triangleConstant : (34^3+2*34^2+30*34 : Int)
    -65*(34^2+34)+1098*34-1944+6=680 := by decide

theorem productCap (a b : Int) (h : a*b+2*(a+b)≤221) :
    (a+2)*(b+2)≤225 := by
  simp only [Int.add_mul, Int.mul_add] at ⊢
  rw [Int.mul_comm a 2]
  omega

theorem twoSideZeroMode : (9 : Nat)*2<35 := by decide

theorem largeSideZeroMode : (273 : Nat)*16+33*36>36*16*9 := by decide

#print axioms triangleConstant
#print axioms productCap
#print axioms twoSideZeroMode
#print axioms largeSideZeroMode
end R6ClosingArithmetic
