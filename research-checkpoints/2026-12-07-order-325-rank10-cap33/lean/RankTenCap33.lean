import Lean
namespace RankTenCap33

theorem coordinateLower (M H ν ell A : Nat)
    (mHigh : M≥35) (halfCap : H≤5) (leaf : ell≤1)
    (budget : M+2*ν≤18+2*ell+2*A+H) :
    5≤A ∧ (ell=0 → 1≤ν → 7≤A) := by omega

theorem chargedCut (e q : Nat) (total : e+q=34) (inside : e≤14)
    (cross : q≤24) (even : e%2=0) :
    (e=10 ∧ q=24) ∨ (e=12 ∧ q=22) ∨ (e=14 ∧ q=20) := by omega

theorem chargeGaps (M : Nat) (large : 35≤M) :
    1+20+2<M ∧ 32<M ∧ 31<M-3 ∧ 2*(9+4)+1<M := by omega

#print axioms coordinateLower
#print axioms chargedCut
#print axioms chargeGaps
end RankTenCap33
