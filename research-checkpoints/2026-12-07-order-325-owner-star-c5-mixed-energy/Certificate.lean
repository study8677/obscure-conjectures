import Std

theorem pairedRequired (pure paired : Nat) (p : pure≤74) (h : 3*28≤pure+paired) : 0<paired := by omega

theorem signDistanceCount (n : Nat) (h : 14≤n) : 16<n+5 := by omega

theorem energyArithmetic :
    (29*35 + 210 + 9*48 : Nat) > 9*168 := by decide

#print axioms pairedRequired
#print axioms signDistanceCount
#print axioms energyArithmetic
