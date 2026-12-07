import Std

theorem fill (c n : Nat) (h : n ≤ 3*c) :
    ∃ x y z : Nat, x ≤ c ∧ y ≤ c ∧ z ≤ c ∧ x+y+z=n := by
  by_cases h1 : n ≤ c
  · exact ⟨n, 0, 0, h1, by omega, by omega, by omega⟩
  · by_cases h2 : n ≤ 2*c
    · exact ⟨c, n-c, 0, by omega, by omega, by omega, by omega⟩
    · exact ⟨c, c, n-2*c, by omega, by omega, by omega, by omega⟩

theorem window (a h : Nat) (lo : 3*a ≤ h) (hi : h ≤ 39)
    (ha : a % 2 = 1) (hh : h % 2 = 1) :
    ∃ x y z : Nat, a ≤ x ∧ x ≤ 13 ∧ a ≤ y ∧ y ≤ 13 ∧ a ≤ z ∧ z ≤ 13 ∧
      x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1 ∧ x+y+z=h := by
  have cap : (h-3*a)/2 ≤ 3*((13-a)/2) := by omega
  obtain ⟨b,c,d,hb,hc,hd,hs⟩ := fill ((13-a)/2) ((h-3*a)/2) cap
  exact ⟨a+2*b, a+2*c, a+2*d, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem twoSmallObstructions (h : Nat) (lo : 3*7 ≤ h) : h ≠ 15 ∧ h ≠ 19 := by omega

#print axioms fill
#print axioms window
#print axioms twoSmallObstructions
