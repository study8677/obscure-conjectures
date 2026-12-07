import Std

theorem maximumSources (n : Nat) (h : 4*n ≤ 10) : n ≤ 2 := by omega

theorem scalarChecks :
    (96*32-3*32*32 : Int)=0 ∧ (96*33-3*33*33 : Int)<0 ∧
    (39 : Nat)-14-32/2=9 ∧ (60 : Nat)-7=53 := by decide

#print axioms maximumSources
#print axioms scalarChecks
