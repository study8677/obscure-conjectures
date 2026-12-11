import AWGNFourteenthFirstMixedGuardFamilyPacket
import AWGNTenthAlignedDisjointGuardActivationSixResidual
import AWGNHistoricalCompactLastGuardActivationSeven

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent joinVectors finSum)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

def FirstMixedGuardFamilyPacketSeven.toHistorical {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+7)→R} {H : LowOneGuardInitialActivationSevenResidual B i j d P y} {I : Fin 2→Fin B.q}
    (R0 : FirstMixedGuardFamilyPacketSeven H I) : HistoricalCompactOn H.stage P.W0 ω v R0.σ := by
  refine ⟨R0.Ω,R0.x,R0.head,R0.wL,R0.xL,R0.xG,R0.mass,R0.xW,R0.xE,?_⟩
  intro D dm dis z
  let τ := fun t=>H.stage.σ (R0.σ t)
  have ts := strict_steps_compose_sequences H.stage.σ R0.σ H.stage.ss R0.ss
  let q := fun t=>orthogonalResidual (fun u=>P.W (τ t) (R0.head.p u)) (R0.head.hp t)
    (coordinates (fun u=>Z (τ t) (B.activatesOneSites i d u)) (H.stage.θ (R0.σ t)))
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>q t) 0
  let u := fun t=>compactSiteWeight (fun _ : Fin 1=>Z (τ t) D) 0
  have uL : RealConverges u 0 :=
    limit_along_strict_steps _ _ (z ▸ P.iw D dm) τ ts
  rw [dot_comm]
  exact normalized_relative_pair_score_nonpositive _ q (fun t=>Z (τ t) D) w u K R0.Ω 0 R0.x (v D)
    (R0.head.external_relative D dm dis)
    (fun _=>le_of_lt (compact_weight_positive _ _)) (fun _=>le_of_lt (compact_weight_positive _ _))
    R0.wL uL (by rw [AwgnFieldToolkit.mul_zero]) R0.xL
    (fun a=>limit_along_strict_steps _ _ (P.iv D dm a) τ ts)

set_option maxHeartbeats 5000000 in
theorem FirstMixedGuardFamilyPacketSeven.head_absorbs_remaining {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l}
    {y : Fin f→Fin (n+7)→R} {H : LowOneGuardInitialActivationSevenResidual B i j d P y} {I : Fin 2→Fin B.q}
    (R0 : FirstMixedGuardFamilyPacketSeven H I)
    (e : Fin B.b) (ed : e≠d) (de : dot (v (B.D d)) (v (B.D e))=0)
    (ep : 0<dot (v (B.D e)) (v (B.D e)))
    (K0 : 0≤K) (sp : ∀ t,0<s t) (z : R0.Ω=0)
    (r : R) (rp : 0<r)
    (op : ∀ a,R0.x a+r*v (B.D e) a=0) :
    let A := appendReservedOwner (B.activatesOneSites i d) (B.D e)
    let E := joinVectors (B.activatesOneProbes i d) (fun _ : Fin 1=>v (B.D e))
    Nonempty (ActivatedSimplexGuards P.W Z P.o (fun D=>D∈base) s K P.H P.Q P.S P.G P.frame A E) := by
  intro A E
  let good := fun D=>D∈base
  let C := B.activatesOneSites i d
  let ref := B.activatesOneProbes i d
  let D := B.D e
  have dm : ∀ a,D≠C a :=
    Fin.addCases (motive:=fun a=>D≠C a)
      (fun a=>by simpa only [C,D,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_left] using B.da e i a)
      (fun _=>by simpa only [C,D,FourteenthLowFamilyLabelsSevenResidual.activatesOneSites,Fin.addCases_right] using (fun eq=>ed (B.di eq)))
  have ort : ∀ a,dot (ref a) (v D)=0 :=
    Fin.addCases (motive:=fun a=>dot (ref a) (v D)=0)
      (fun a=>by simpa only [ref,D,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_left] using B.ed i a.succ e)
      (fun _=>by simpa only [ref,D,FourteenthLowFamilyLabelsSevenResidual.activatesOneProbes,joinVectors,Fin.addCases_right] using de)
  have x : R0.x=(fun a=> -(r*v D a)) := funext (fun a=>by have eq:=op a;dsimp [D];grind only)
  let τ := fun t=>H.stage.σ (R0.σ t)
  have ts := strict_steps_compose_sequences H.stage.σ R0.σ H.stage.ss R0.ss
  obtain ⟨_,act,_⟩ := R0.toHistorical.activateRemainingGuardOnSampledBaseSeven R0.ss P.WL K0 sp H.mem H.inj H.pInd H.pW
    D (B.dm e) dm (B.dz e) ep ort r rp z x P.iw P.iv
  exact ⟨act.unbaseSixResidual τ ts⟩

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
