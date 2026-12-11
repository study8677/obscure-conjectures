import AWGNFourteenthRankFourFourCoversTwoGuardsReduceToTwoMixed
import AWGNFourteenthRankFourTwoDisjointMixedPairsTwoCoversComplete

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates)

set_option maxHeartbeats 20000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_four_covers_two_guards_complete {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hq : B.q=4) (hb : B.b=2) (ha : B.a=4) (count : base.length=h+f)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (DependentSizedSubtargetWitness (B.q+B.b) (fun D=>D∈base) Z B.F (3+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 5 (fun D=>D∈base) Z B.F (3+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (3+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (3+f)) := by
  rcases B.rank_four_four_covers_two_guards_reduce_to_two_mixed hq hb ha count P K0 sp y yl with
    win|win|win|win|⟨i,j,d,g,ji,gd,iz,jz,r,u,rp,up,ab,cd⟩
  · exact Or.inl win
  · exact Or.inr (Or.inl win)
  · exact Or.inr (Or.inr (Or.inl win))
  · exact Or.inr (Or.inr (Or.inr win))
  · have rest : ∀ i j : Fin 4,i≠j→∃ a b : Fin 4,a≠i ∧ a≠j ∧ b≠i ∧ b≠j ∧ a≠b := by decide
    let I := Fin.cast hq i
    let J := Fin.cast hq j
    obtain ⟨a,b,ai,aj,bi,bj,abNe⟩ := rest I J (fun e=>ji (Fin.ext (congrArg (fun x : Fin 4=>x.val) e.symm)))
    let m₀ := Fin.cast hq.symm a
    let m₁ := Fin.cast hq.symm b
    have mi : m₀≠i := fun e=>ai (Fin.ext (congrArg (fun x : Fin B.q=>x.val) e))
    have mj : m₀≠j := fun e=>aj (Fin.ext (congrArg (fun x : Fin B.q=>x.val) e))
    have ni : m₁≠i := fun e=>bi (Fin.ext (congrArg (fun x : Fin B.q=>x.val) e))
    have nj : m₁≠j := fun e=>bj (Fin.ext (congrArg (fun x : Fin B.q=>x.val) e))
    have mn : m₀≠m₁ := fun e=>abNe (Fin.ext (congrArg (fun x : Fin B.q=>x.val) e))
    have raw := (B.four_tail_rank_exact hq count i j m₀ m₁ (Ne.symm ji) (Ne.symm mi) (Ne.symm ni)
      (Ne.symm mj) (Ne.symm nj) mn).trans ha
    have rank : (B.k i+B.k j)+(B.k m₀+B.k m₁)=4 := by omega
    rcases B.rank_four_two_disjoint_mixed_pairs_two_covers_complete i j m₀ m₁
      (Ne.symm ji) d g (Ne.symm gd) mi mj ni nj mn P y yl K0 sp rank iz r rp ab jz u up cd with win|win
    · exact Or.inr (Or.inr (Or.inl win))
    · exact Or.inr (Or.inr (Or.inr win))

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for ax in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError m!"unexpected axiom {ax} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
