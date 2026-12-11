import AWGNFourteenthRankFourInitialMixedOnlyDisjointPair
import AWGNFourteenthRankFourMixedThenPureRetainedComplete

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates CoordinateIndependent)

set_option maxHeartbeats 21000000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_four_initial_mixed_pair_complete {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    (i : Fin B.q) (d : Fin B.b)
    (hq : B.q=4) (ha : B.a=4) (count : base.length=h+f)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (y : Fin f→Fin (n+7)→R) (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j))
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (iz : (P.cov i).pk.weight=0) (u : R) (up : 0<u)
    (ab : ∀ a,(P.cov i).pk.val a+u*v (B.D d) a=0) :
    Nonempty (DependentSizedSubtargetWitness 4 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (DependentSizedSubtargetWitness 3 (fun D=>D∈base) Z B.F (f+2)) ∨
    Nonempty (DependentSizedSubtargetWitness 2 (fun D=>D∈base) Z B.F (2+f)) ∨
    Nonempty (TwoMacroSubtargetWitness base Z B.F (f+2)) := by
  rcases B.rank_four_initial_mixed_pair_until_disjoint_pair i d hq ha count P y yl K0 sp iz u up ab with
    win|win|win|win|⟨I,Ii,hi,H,σ,ss,X,k,l,kl,kz,lz,r,rp,opp⟩
  · exact Or.inl win
  · exact Or.inr (Or.inl win)
  · exact Or.inr (Or.inr (Or.inl win))
  · exact Or.inr (Or.inr (Or.inr win))
  · have existsThird : ∀ a b : Fin 3,∃ c,c≠a ∧ c≠b := by decide
    obtain ⟨m,mk,ml⟩ := existsThird k l
    have rk := (B.four_tail_rank_exact hq count i (I k) (I l) (I m) (Ne.symm (hi _))
      (Ne.symm (hi _)) (Ne.symm (hi _)) (fun x=>kl (Ii x)) (fun x=>mk (Ii x.symm)) (fun x=>ml (Ii x.symm))).trans ha
    exact Or.inr (B.rank_four_mixed_then_pure_retained_complete i (I 0) (I k) (I l) (I m)
      (Ne.symm (hi k)) (Ne.symm (hi l)) (fun e=>kl (Ii e)) d (hi m) (fun e=>mk (Ii e)) (fun e=>ml (Ii e))
      P y yl H K0 sp (by omega) σ ss X iz u up ab kz lz r rp opp)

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
