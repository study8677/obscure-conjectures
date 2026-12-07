import Std

theorem conflictSplit (x y : Nat) (h : x=0 ∨ y=0) :
    ¬(0<x ∧ 0<y) := by omega

theorem contrastScalar (a b : Int) :
    2*a*a+2*b*b-(a+b)*(a+b) = a*a+b*b-2*a*b := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]
  rw [Int.mul_comm b a]
  omega

theorem remaining : (6 : Nat)-5=1 ∧ (7 : Nat)-6=1 := by decide

#print axioms conflictSplit
#print axioms contrastScalar
#print axioms remaining
