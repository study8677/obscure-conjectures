import AWGNFourteenthOpposedGaugeHistory
import AWGNFourteenthRankThreeOpposedTwoGuardPacket

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 1500000 in
theorem FourteenthLowFamilyLabelsSevenResidual.rank_three_opposed_pair_prepared_entry {m n f h : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    (B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h)
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    (P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l)
    (i j k : Fin B.q) (ij : i≠j) (ki : k≠i) (kj : k≠j)
    (iz : (P.cov i).pk.weight=0) (jz : (P.cov j).pk.weight=0)
    (r : R) (rp : 0<r) (opp : (P.cov i).pk.val=(fun a=> -(r*(P.cov j).pk.val a)))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (y : Fin f→Fin (n+7)→R)
    (yl : ∀ i j,RealConverges (fun t=>Z t (B.F i) j) (y i j)) :
    ∃ H : FourteenthOpposedInitialBlendSevenResidual B i j P y,
      opposedInitialBlendGaugeHistorySeven H ∧
      (∀ d,dot (P.cov j).pk.val (v (B.D d))=0) ∧
      Nonempty (RankThreeOpposedTwoGuardPacketSeven H (fun _=>k)) := by
  let p := fun k=>(P.cov k).pk
  let U := fun t k=>coordinates (fun a=>Z t (B.A k a)) ((p k).α t)
  let Q := fun t k=>orthogonalResidual (fun a=>P.W t ((p k).p a)) ((p k).h t) (U t k)
  let w := fun t k=>compactSiteWeight (fun _ : Fin 1=>Q t k) 0
  have polar k (kz : (p k).weight=0) d : dot (p k).val (v (B.D d))≤0 := by
    let u := fun t=>compactSiteWeight (fun _ : Fin 1=>Z t (B.D d)) 0
    exact normalized_relative_pair_score_nonpositive _ (fun t=>Q t k) (fun t=>Z t (B.D d))
      (fun t=>w t k) u K 0 0 (p k).val (v (B.D d))
      (covering_simplex_external_relative (p k) _ (B.dm d) (B.da d k))
      (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
      (kz ▸ (p k).weightL) (B.dz d ▸ P.iw _ (B.dm d)) (by rw [AwgnFieldToolkit.zero_mul])
      (p k).valL (P.iv _ (B.dm d))
  have orth d : dot (p j).val (v (B.D d))=0 := by
    have x := polar i iz d
    have y := polar j jz d
    have e : (p i).val=(fun a=>(-r)*(p j).val a) := by
      rw [opp]
      funext a
      rw [AwgnFieldToolkit.neg_mul]
    rw [e,dot_scale_left_real] at x
    have L := positive_scale_le_cancel rp (show r*(-dot (p j).val (v (B.D d)))≤r*0 by grind only)
    grind only
  have rel l : (p i).val l+r*(p j).val l=0 := by
    have E := congrFun opp l
    change (p i).val l= -(r*(p j).val l) at E
    grind only
  obtain ⟨G⟩ := B.pair_opposed_historical_blend i j ij P iz jz r rp rel K0 sp y yl
  let H : FourteenthOpposedInitialBlendSevenResidual B i j P y :=
    ⟨G.J,G.α,G.pos,G.mass,G.inj,G.mem,G.fdis,G.pInd,G.pW,G.pY,G.pOther,G.rate,G.probe,G.g,G.gp,G.van,G.room,G.Cal,G.cRoom,G.cL⟩
  exact ⟨H,G.hist,orth,H.rank_three_opposed_two_guard_first_packet (fun _=>k) (fun _=>ki) (fun _=>kj) sp⟩

end AwgnCompletion
open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
