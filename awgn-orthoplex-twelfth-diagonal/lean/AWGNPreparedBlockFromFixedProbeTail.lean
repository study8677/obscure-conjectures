import AWGNPreparedFamilyZeroTargetEdges
import AWGNProjectionSamePhysicalOwnerRows

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 9000000 in
theorem prepare_block_cross_budget_on_given_owner_cover {m n d a r : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (sp : ∀ t,0<s t)
    (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin a→CentroidBlock m) (ag : ∀ i,good (A i)) (ai : Function.Injective A)
    (p : Fin r→Fin n) (loc : Fin r→Fin a) (pi : Function.Injective p)
    (po : ∀ i,o (p i)=A (loc i)) (hp : ∀ t,CoordinateIndependent (fun i=>W t (p i)))
    (γ : Nat→Fin a→R) (gp : ∀ t i,0<γ t i) (gm : ∀ t,finSum (γ t)=1)
    (rate : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (fun l=>Z t (A l)) K i j*γ t j/γ t i) 0) :
    ∃ J : Nat, ∃ P : PreparedBlockCrossBudget (fun t=>W (t+J)) (fun t=>Z (t+J)) o good
        (fun t=>s (t+J)) K S A (fun t=>γ (t+J)),
      ∀ t x,orthogonalResidual (fun i=>W (t+J) (P.p i)) (P.hp t) x=
        orthogonalResidual (fun i=>W (t+J) (p i)) (hp (t+J)) x := by
  obtain ⟨e,b,M,M0,ML,e0,b0,eL,bL,_,J,tails⟩ :=
    physical_weighted_deficit_projection_with_axis_and_coefficient_rate W Z o A good ag (fun _ _ h=>ai h)
      s K H Q S G sp fr p loc (fun _ _ h=>pi h) po hp γ gp gm rate
  let Sh := fun (u : Nat→R) (a : R) (h : RealConverges u a)=>convergence_after_common_tail u a h J
  refine ⟨J,⟨r,p,loc,po,(fun t=>hp (t+J)),(fun t=>e (t+J)),(fun t=>b (t+J)),(fun t=>M (t+J)),
    (fun t=>e0 _),(fun t=>b0 _),(fun t=>M0 _),Sh _ _ eL,Sh _ _ bL,Sh _ _ ML,
    (fun t D hd dd=>(tails _ (by omega)).1 D hd dd),
    (fun t i hi=>(tails _ (by omega)).2.1 i hi),(fun t i=>(tails _ (by omega)).2.2 i)⟩,?_⟩
  intro t x
  rfl

def PreparedBlockCrossBudget.alongPreparedFamily {m n d a : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R}
    {K S : R} {A : Fin a→CentroidBlock m} {γ : Nat→Fin a→R}
    (P : PreparedBlockCrossBudget W Z o good s K S A γ) (σ : Nat→Nat) (ss : StrictSteps σ) :
    PreparedBlockCrossBudget (fun t=>W (σ t)) (fun t=>Z (σ t)) o good
      (fun t=>s (σ t)) K S A (fun t=>γ (σ t)) := by
  let L := fun (u : Nat→R) (a : R) (H : RealConverges u a)=>limit_along_strict_steps u a H σ ss
  exact ⟨P.r,P.p,P.loc,P.po,(fun t=>P.hp (σ t)),
    (fun t=>P.loss (σ t)),(fun t=>P.axis (σ t)),(fun t=>P.coeff (σ t)),
    (fun t=>P.loss0 _),(fun t=>P.axis0 _),(fun t=>P.coeff0 _),
    L _ _ P.lossL,L _ _ P.axisL,L _ _ P.coeffL,
    (fun t=>P.ext (σ t)),(fun t=>P.ax (σ t)),(fun t=>P.budget (σ t))⟩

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
