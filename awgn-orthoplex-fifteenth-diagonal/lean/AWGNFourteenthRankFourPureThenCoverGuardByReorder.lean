import AWGNFourteenthRankFourMixedThenPureRetainedComplete

namespace AwgnCompletion
local notation "R" => RatCompletion

set_option maxHeartbeats 13000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_pure_then_cover_guard_by_reorder {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i j k l : Fin B.q) (ij : i≠j) (ik : i≠k) (jk : j≠k) (lk : l≠k) (li : l≠i) (lj : l≠j)
    (d : Fin B.b) (rank : (B.k i+B.k j)+(B.k k+B.k l)=4)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0) (r : R) (rp : 0<r)
    (first : ∀ a,(P.cov i).pk.val a+r*(P.cov j).pk.val a=0)
    (kz : (P.cov k).pk.weight=0) (u : R) (up : 0<u)
    (second : ∀ a,(P.cov k).pk.val a+u*v (B.D d) a=0) :
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+2)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  obtain ⟨H⟩ := B.low_one_guard_initial_activation k i (Ne.symm ik) d P kz u up second K0 sp y yl
  obtain ⟨σ,ss,⟨X⟩⟩ := H.stage.compactOn_some P.WL H.mem H.inj sp ω v P.iw P.iv
  exact B.rank_four_mixed_then_pure_retained_complete k i i j l (Ne.symm ik) (Ne.symm jk) ij d lk li lj
    P y yl H K0 sp (by omega) σ ss X kz u up second iz jz r rp first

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
