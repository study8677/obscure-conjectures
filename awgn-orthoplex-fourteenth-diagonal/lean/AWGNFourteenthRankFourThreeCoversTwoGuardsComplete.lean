import AWGNFourteenthTwoRetainedTailPick
import AWGNFourteenthRankFourThreeCoversTwoGuardsUntilPurePair
import AWGNFourteenthRankFourPurePairTwoGuardsComplete
import AWGNFourteenthRankFourMixedPairLoneGuardComplete

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates)

set_option maxHeartbeats 20000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_three_covers_two_guards_complete {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (hq : B.q=3) (hb : B.b=2) (ha : B.a=4) (count : base.length=h+f)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    let _V : Fin (B.q+(B.b+f))→Fin (n+7)→R := Fin.addCases
      (fun a=>(P.cov a).pk.val) (Fin.addCases (fun a=>v (B.D a)) y)
    let _g : Fin (B.q+(B.b+f))→R := Fin.addCases
      (fun a=>(P.cov a).pk.weight) (Fin.addCases (fun _ : Fin B.b=>(0:R)) (fun _ : Fin f=>1))
    Nonempty (DependentSizedSubtargetWitness (B.q+B.b) (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  rcases B.rank_four_three_covers_two_guards_until_pure_pair hq hb ha count P K0 sp y yl with
    win|win|win|win|win|⟨i,j,ij,iz,jz,u,up,ab,qg⟩
  · exact Or.inl win
  · exact Or.inr (Or.inl win)
  · exact Or.inr (Or.inr (Or.inl win))
  · exact Or.inr (Or.inr (Or.inr (Or.inl win)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr win)))
  · exact Or.inr (B.rank_four_pure_pair_two_guards_complete i j ij hq hb ha count P y yl K0 sp iz jz u up ab qg)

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
