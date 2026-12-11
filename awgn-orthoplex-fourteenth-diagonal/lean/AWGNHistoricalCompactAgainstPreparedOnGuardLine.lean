import AWGNPreparedGuardSponsorRay
import AWGNTwoPreparedOneSidedLineFullTargets

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 1300000 in
theorem HistoricalCompactOn.against_prepared_one_guard_line {m n d a h b f : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R} {K H Q S G : R}
    {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {E : Fin h→Fin d→R}
    {act : ActivatedSimplexGuards W Z o good s K H Q S G fr A E}
    {W0 : Fin n→Fin d→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R} {σ : Nat→Nat}
    (P : HistoricalCompactOn act W0 ω v σ) (ss : StrictSteps σ) (sp : ∀ t,0<s t)
    (B : Fin b→CentroidBlock m) (F : Fin f→CentroidBlock m)
    (bg : ∀ i,good (B i)) (fg : ∀ i,good (F i))
    (ba : ∀ i j,B i≠A j) (fa : ∀ i j,F i≠A j) (fb : ∀ i j,F i≠B j)
    (β : Nat→Fin b→R) (bp : ∀ t i,0≤β t i) (bm : ∀ t,finSum (β t)=1)
    (B0 : PreparedBlockCrossBudget W Z o good s K S B β)
    (y : Fin d→R) (z : Fin f→Fin d→R) (Ξ : R)
    (D : Fin d→R) (dp : 0<dot D D) (cx cy : R) (cf : Fin f→R)
    (cx0 : cx≤0) (cy0 : cy≤0) (cf0 : ∀ i,cf i≤0)
    (xp : P.val=(fun j=>cx*D j)) (yp : y=(fun j=>cy*D j)) (zp : ∀ i,z i=(fun j=>cf i*D j))
    (yN : Ξ+coordSize y=1)
    (cap : ∀ t i j,i≠j→dot (Z t (F i)) (Z t (F j))≤K) :
    let V := fun t=>coordinates (fun i=>Z t (B i)) (β t)
    let VQ := fun t=>orthogonalResidual (fun i=>W t (B0.p i)) (B0.hp t) (V t)
    let q := fun t=>compactSiteWeight (fun _ : Fin 1=>VQ t) 0
    RealConverges q Ξ →
    (∀ j,RealConverges (fun t=>q t*VQ t j) (y j)) →
    (∀ i j,RealConverges (fun t=>Z t (F i) j) (z i j)) →
    let τ := fun t=>act.σ (σ t)
    let U := fun t=>coordinates (fun i=>Z (τ t) (A i)) (act.θ (σ t))
    let Rf := fun t=>orthogonalResidual (fun i=>W (τ t) (P.block.p i)) (P.block.hp t) (U t)
    HasTargetDotEdges (2+f) (fun t=>Fin.addCases (m:=2)
      (Fin.cases (U t) (fun _ : Fin 1=>V (τ t))) (fun i=>Z (τ t) (F i))) ∨
      (((P.weight=0 ∧ cx<0 ∧ (∀ j,RealConverges (fun t=>VQ (τ t) j) 0)) ∨
        (Ξ=0 ∧ cy<0 ∧ (∀ j,RealConverges (fun t=>Rf t j) 0))) ∧
        ∀ i j,RealConverges (fun t=>Z (τ t) (F i) j) 0) := by
  intro V VQ q ql yl zl τ U Rf
  have ts : StrictSteps τ := strict_steps_compose_sequences act.σ σ act.ss ss
  let Lτ := fun (U : Nat→R) (x : R) (H : RealConverges U x)=>limit_along_strict_steps U x H τ ts
  exact two_prepared_one_sided_line_full_targets (fun t=>W (τ t)) (fun t=>Z (τ t)) o good
    (fun t=>s (τ t)) K S (fun t=>sp (τ t)) A B F bg fg ba fa fb
    (fun t=>act.θ (σ t)) (fun t=>β (τ t)) (fun t i=>bp (τ t) i) (fun t=>bm (τ t)) P.block
    (B0.alongPreparedFamily τ ts) P.val y z P.weight Ξ D dp cx cy cf cx0 cy0 cf0 xp yp zp P.mass yN
    (fun t i j ne=>cap (τ t) i j ne) P.limW (Lτ _ _ ql) P.limV
    (fun j=>Lτ _ _ (yl j)) (fun i j=>Lτ _ _ (zl i j))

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
