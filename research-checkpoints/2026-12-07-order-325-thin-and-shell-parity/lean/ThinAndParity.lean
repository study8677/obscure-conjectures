import Lean
namespace ThinAndParity

theorem coverGap (h : Nat) (hh : 3≤h ∧ h≤6) :
    24<11*h-h*(h-1)/2 := by
  have c : h=3 ∨ h=4 ∨ h=5 ∨ h=6 := by omega
  rcases c with rfl|rfl|rfl|rfl <;> decide

theorem twoHubGap (U C : Nat) (large : 24≤U) (cover : U≤C+1) (small : C≤24) :
    2*5+2*(24-C)<36 := by omega

theorem e6rankCap (m : Nat) (cap : m≤10) (no9 : m≠9) (no10 : m≠10) :
    m≤8 := by omega

theorem e7rankCap (m : Nat) (cap : m≤16) (no15 : m≠15) :
    m≤14 ∨ m=16 := by omega

theorem mixedParity (switch : Nat) : (1+switch)%2 ≠ switch%2 := by omega

#print axioms coverGap
#print axioms twoHubGap
#print axioms e6rankCap
#print axioms e7rankCap
#print axioms mixedParity
end ThinAndParity
