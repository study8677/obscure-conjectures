import Lean
namespace RankTenCap36
theorem oddCuts (e q : Nat) (total : e+q=37)
    (inside : e≤20) (cross : q≤21) (even : e%2=0) :
    (e=20 ∧ q=17) ∨ (e=18 ∧ q=19) ∨ (e=16 ∧ q=21) := by omega

theorem fourNegatives (e q m : Nat) (total : e+q=m)
    (inside : e≤14) (cross : q≤24) (evenE : e%2=0) (evenQ : q%2=0)
    (large : m≥37) : e=14 ∧ q=24 := by omega

theorem triangleGaps :
    246<254 ∧ 324<352 ∧ 242<253 ∧ 313<351 ∧ 249<252 ∧ 326<350 := by decide

#print axioms oddCuts
#print axioms fourNegatives
#print axioms triangleGaps
end RankTenCap36
