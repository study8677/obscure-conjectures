import AWGNPhysicalPairSingletonOwnerUnion
import AWGNFourteenthLowAllGuardsInitialActivationSevenResidual
import AWGNFourteenthRankThreeOpposedTwoGuardPacket
import AWGNStableGroupsAfterOpposedSponsorsSix
import AWGNAnyOrthogonalThreeFamilyFullSpanSix
import AWGNCenteredSimplexRatesRebase

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 1400000 in
theorem RankThreeOpposedTwoGuardPacketSeven.retained_absorbs_supported_guards_stage {m n f h b : Nat}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {base : List (CentroidBlock m)} {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+7)→R} {H : FourteenthOpposedInitialBlendSevenResidual B i j P y} {k : Fin B.q}
    (R0 : RankThreeOpposedTwoGuardPacketSeven H (fun _=>k))
    (I : Fin b→Fin B.b) (Ii : Function.Injective I)
    (K0 : 0≤K) (sp : ∀ t,0<s t)
    (kz : (P.cov k).pk.weight=0) (c : Fin b→R) (cp : ∀ d,0<c d)
    (opp : (P.cov k).pk.val=(fun a=> -(coordinates (fun d=>v (B.D (I d))) c a))) :
    let ρ := fun t=>R0.σ t+H.J
    let rs : StrictSteps ρ := fun t=>Nat.add_lt_add_right (R0.ss t) H.J
    let good := fun D=>D∈base
    let Wρ := fun t=>P.W (ρ t)
    let Zρ := fun t=>Z (ρ t)
    let sρ := fun t=>s (ρ t)
    let fr := physical_mixed_frame_along_strict_steps Z P.W P.o good s K P.H P.Q P.S P.G ρ rs P.frame
    Nonempty (ActivatedSimplexGuards Wρ Zρ P.o good sρ K P.H P.Q P.S P.G fr
      (Fin.addCases (B.A k) (fun d=>B.D (I d)))
      (joinVectors (fun a : Fin (B.k k)=>v (B.A k a.succ)) (fun d=>v (B.D (I d))))) := by
  intro ρ rs good Wρ Zρ sρ fr
  let Lρ := fun (U : Nat→R) (a : R) (H : RealConverges U a)=>limit_along_strict_steps U a H ρ rs
  let C := B.A k
  let T := fun a : Fin (B.k k)=>v (C a.succ)
  let D := fun a=>B.D (I a)
  let V := fun a=>v (D a)
  let ref := joinVectors T V
  let M : Fin ((B.k k+1)+b)→CentroidBlock m := Fin.addCases C D
  have vi := independent_injective_owner_subframe (fun d=>v (B.D d)) B.dd I (fun _ _ e=>Ii e)
  have ri : CoordinateIndependent ref := AwgnFieldProjection.independent_orthogonal_join _ _
    (B.tail_independent k) vi (fun a d=>B.ed k a.succ (I d))
  have AI : Function.Injective M := fin_join_injective_disjoint C D (B.ai k)
    (fun _ _ e=>Ii (B.di e)) (fun a d=>Ne.symm (B.da (I d) k a))
  have geom := physical_mixed_frame_limit_geometry P.W P.W0 P.WL Z P.o good s K P.H P.Q P.S P.G P.frame
  have norm A (ag : good A) i : dot (P.W0 i) (v A)=0 := geom.2.1 _ ag _ _
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>compact_weight_profile_mass _ _) (P.iv _ ag) i
  have rn i a : dot (P.W0 i) (ref a)=0 := Fin.addCases (motive:=fun a=>dot (P.W0 i) (ref a)=0)
    (fun a=>by simpa only [ref,joinVectors,Fin.addCases_left,T,C] using norm _ (B.am k a.succ) i)
    (fun a=>by simpa only [ref,joinVectors,Fin.addCases_right,V,D] using norm _ (B.dm (I a)) i) a
  let pk := (P.cov k).pk.rebase ρ rs
  obtain ⟨ready⟩ := (P.cov k).centered P.WL P.frame (B.am k) kz (B.lp k) (B.lm k) (B.lz k)
    (fun a=>P.iv _ (B.am k a))
  exact physical_simplex_first_regular_activation Wρ P.W0 geom.1 (fun a j=>Lρ _ _ (P.WL a j)) Zρ P.o good sρ
    K P.H P.Q P.S P.G fr K0 (fun t=>sp (ρ t)) C D (B.am k) (fun d=>B.dm (I d)) AI v pk kz
    (ready.along ρ rs) 0 Fin.succ c cp opp ri rn (fun d a=>Lρ _ _ (P.iv _ (B.dm (I d)) a))
    (fun d=>B.dz (I d) ▸ Lρ _ _ (P.iw _ (B.dm (I d)))) (fun d a=>B.da (I d) k a)

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
