import AWGNFourteenthRankFourPurePairLoneGuardComplete
import AWGNFourteenthRankFourInitialMixedPairComplete
import AWGNFourteenthFourTailLoneGuardInitialPairRoutes

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates)

set_option maxHeartbeats 20000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.four_tail_lone_guard_complete {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hq : B.q=4) (hb : B.b=1) (ha : B.a=4) (count : base.length=h+f)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    Nonempty (DependentSizedSubtargetWitness (B.q+B.b) (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  rcases B.four_tail_lone_guard_initial_pair_routes hq hb ha count P K0 sp y yl with
    win|win|win|win|⟨i,j,ij,iz,jz,u,up,ab,qg⟩|⟨i,d,iz,u,up,ab⟩
  · exact Or.inl win
  · exact Or.inr (Or.inr (Or.inl win))
  · exact Or.inr (Or.inr (Or.inr (Or.inl win)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr win)))
  · let d : Fin B.b := Fin.cast hb.symm 0
    exact Or.inr (B.rank_four_pure_pair_lone_guard_complete i j ij d hq ha count P y yl K0 sp iz jz u up ab (qg d))
  · rcases B.rank_four_initial_mixed_pair_complete i d hq ha count P y yl K0 sp iz u up ab with win|win|win|win
    · exact Or.inr (Or.inl win)
    · exact Or.inr (Or.inr (Or.inl (by simpa only [Nat.add_comm f 2] using win)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl win)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr win)))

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
