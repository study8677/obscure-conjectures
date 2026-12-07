import Lean
namespace RankNineTenMissing
theorem fourNegativeGap : (List.range 5).all (fun s =>
    2*(72+70)+21+30+3*(s*(s-1)/2)+1 < 9*35+4*(6+s)) = true := by decide
theorem satellitePair (b U : Nat) (hb : b≤9) (pairs : b≤U ∧ 6≤U) :
    5*b≤4*U+9 := by omega
theorem caps : 2*(72+80)+10<9*35 ∧ 2*(72+70)+25<9*35 ∧
    2*(72+60)+37<9*35 ∧ 2*(72+63)+37<9*39 := by decide
#print axioms fourNegativeGap
#print axioms satellitePair
#print axioms caps
end RankNineTenMissing
