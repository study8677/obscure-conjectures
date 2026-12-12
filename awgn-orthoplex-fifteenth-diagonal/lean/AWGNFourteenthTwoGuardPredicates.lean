import AWGNFourteenthLowLastTwoGuardCensusSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

def FourteenthLowFamilyLabelsSevenResidual.opposed_two_macros {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l) : Prop :=
    ∃ (i j : Fin B.q) (r : R), i≠j ∧ (P.cov i).pk.weight=0 ∧ (P.cov j).pk.weight=0 ∧
      0<r ∧ ∀ u,(P.cov i).pk.val u+r*(P.cov j).pk.val u=0

def FourteenthLowFamilyLabelsSevenResidual.full_guards_single_macro {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) {Z : Nat→CentroidBlock m→Fin (n+7)→R}
    {s : Nat→R} {K : R} (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l) : Prop :=
  ∃ (i j : Fin B.q) (c : Fin B.b→R),i≠j ∧ (P.cov i).pk.weight=0 ∧ (∀ d,0<c d) ∧
    (P.cov i).pk.val=(fun u=> -(coordinates (fun d=>v (B.D d)) c u))


def FourteenthLowFamilyLabelsSevenResidual.last_four_positive {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h) {Z : Nat→CentroidBlock m→Fin (n+7)→R}
    {s : Nat→R} {K : R} (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l) : Prop :=
    ∃ (i j : Fin B.q) (d e : Fin B.b) (r u w : R),i≠j ∧ d≠e ∧ (P.cov i).pk.weight=0 ∧ (P.cov j).pk.weight=0 ∧
      0<r ∧ 0<u ∧ 0<w ∧
      (∀ a,(P.cov i).pk.val a+r*(P.cov j).pk.val a+u*v (B.D d) a+w*v (B.D e) a=0) ∧
      CoordinateIndependent (Fin.cases (P.cov j).pk.val (Fin.cases (v (B.D d)) (fun _ : Fin 1=>v (B.D e))))


end AwgnCompletion
