import Std

theorem triangleGap : (70+16*10+16*15/2 : Int) < (684+20)/2 := by decide

theorem sumGap : (334260 : Nat) = 1368*241+4572 := by decide

theorem jointBounds :
    ([0,1368,1368,1260,1332,1368,1368,1368,1332,1368,1368,1332,1258,1332] : List Nat).all
      (fun n => n ≤ 1368) = true := by decide

#print axioms triangleGap
#print axioms sumGap
#print axioms jointBounds
