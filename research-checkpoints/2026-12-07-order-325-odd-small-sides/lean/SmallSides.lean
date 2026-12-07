import Lean
namespace SmallSides

theorem lastCase (m k l a b : Nat) (large : m≥80)
    (hk : 5≤k ∧ k≤7) (hl : 5≤l ∧ l≤7)
    (specialA : a≤10-l) (specialB : b≤10-k) (oddA : a%2=1) (oddB : b%2=1)
    (sumA : m≤63+2*k+a) (sumB : m≤63+2*l+b) :
    m=80 ∧ k=7 ∧ l=7 := by omega

theorem cap78 (m : Nat) (oddSides : m%2=0) (notLarge : m<80) : m≤78 := by omega

theorem fourBound (m b D : Nat)
    (cases : m≤D+27 ∨ (m≤2*D+18 ∧ m≤b+4) ∨ m≤b+2) :
    m≤max (D+27) (max (min (2*D+18) (b+4)) (b+2)) := by omega

#print axioms lastCase
#print axioms cap78
#print axioms fourBound
end SmallSides
