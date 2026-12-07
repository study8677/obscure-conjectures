import Lean
namespace RankNineDense

theorem row36 (a b A : Nat) (ha : a≤2) (hb : b≤8) (hA : A≤90) :
    2*(72+A)+7*a+b<9*39 := by omega

theorem row32triple (a b A : Nat) (ha : a≤2) (hb : b≤8) (hA : A≤75) :
    2*(72+A)+7*a+b<9*35+2 := by omega

theorem row32rest (a b A : Nat) (hb : b≤8)
    (h : (a=0 ∧ A≤80) ∨ (a=2 ∧ A≤64) ∨ (a≤3 ∧ A≤54)) :
    2*(72+A)+7*a+b<9*35 := by omega

theorem evenCap (m : Nat) (even : m%2=0) (cap : m≤30) (x : m≠28) (y : m≠30) : m≤26 := by omega

#print axioms row36
#print axioms row32triple
#print axioms row32rest
#print axioms evenCap
end RankNineDense
