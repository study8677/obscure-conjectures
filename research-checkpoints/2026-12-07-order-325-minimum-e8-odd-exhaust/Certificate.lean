import Std

theorem orbitTotal11 : (6048 : Nat) + 120960 + 145152 = 272160 := by decide

theorem possibleOdd (m : Nat) (lo : 7 ≤ m) (hi : m ≤ 24) (h : m % 2 = 1) :
    m=7 ∨ m=9 ∨ m=11 ∨ m=13 ∨ m=15 ∨ m=17 ∨ m=19 ∨ m=21 ∨ m=23 := by omega

#print axioms orbitTotal11
#print axioms possibleOdd
