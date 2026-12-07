import Std

theorem starFractionForced (x : Int) (a : -8 ≤ 14*x+1)
    (b : 14*x+1 ≤ 8) : x = 0 := by omega

theorem integerExteriorForced (x : Int) (a : -4 ≤ 7*x)
    (b : 7*x ≤ 4) : x = 0 := by omega

theorem packingComparison :
    (3*16 : Nat)<62 ∧ 92*77<72*105 ∧ 46*20>14*7 := by decide

#print axioms starFractionForced
#print axioms integerExteriorForced
#print axioms packingComparison
