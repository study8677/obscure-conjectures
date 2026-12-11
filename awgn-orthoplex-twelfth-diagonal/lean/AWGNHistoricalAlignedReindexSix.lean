import AWGNAlignedTwoHistoricalSpareOnlyGuardPairs
import AWGNHistoricalCompactLastGuardActivation

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)

structure PhysicalCompactTrace {m n d a h : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin a→CentroidBlock m) (E : Fin h→Fin d→R) (W0 : Fin n→Fin d→R)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R)
    (τ : Nat→Nat) (α : Nat→Fin a→R) (u : R) (x : Fin d→R) where
  block : PreparedBlockCrossBudget (fun t=>W (τ t)) (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K S A α
  limW : let res := fun t=>orthogonalResidual (fun i=>W (τ t) (block.p i)) (block.hp t)
          (coordinates (fun i=>Z (τ t) (A i)) (α t))
    RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>res t) 0) u
  limV : let res := fun t=>orthogonalResidual (fun i=>W (τ t) (block.p i)) (block.hp t)
          (coordinates (fun i=>Z (τ t) (A i)) (α t))
    ∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>res t) 0*res t j) (x j)
  global : let U := fun t=>coordinates (fun i=>Z (τ t) (A i)) (α t)
    let res := fun t=>orthogonalResidual (fun i=>W (τ t) (block.p i)) (block.hp t) (U t)
    ∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>res t) 0*
      orthogonalResidual (W (τ t)) (fr.2.2.2.2.2.2.2.1 (τ t)) (U t) j) (x j)
  mass : u+coordSize x=1
  orthW : ∀ i,dot (W0 i) x=0
  orthE : ∀ i,dot (E i) x=0
  polar : ∀ D,good D→(∀ i,D≠A i)→ω D=0→dot (v D) x≤0

def HistoricalCompactOn.reindexAlignedStageSix {m n d a h : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {E : Fin h→Fin d→R} {W0 : Fin n→Fin d→R}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R}
    {L₁ L₂ : ActivatedSimplexGuards W Z o good s K H Q S G fr A E}
    {σ δ : Nat→Nat} (P : HistoricalCompactOn L₁ W0 ω v σ)
    (η : Nat→Nat) (es : StrictSteps η)
    (time : (fun t=>L₂.σ (δ t))=(fun t=>L₁.σ (σ (η t))))
    (mass : (fun t=>L₂.θ (δ t))=(fun t=>L₁.θ (σ (η t)))) :
    HistoricalCompactOn L₂ W0 ω v δ := by
  let Q := P.along η es
  have X : PhysicalCompactTrace fr A E W0 ω v (fun t=>L₁.σ (σ (η t))) (fun t=>L₁.θ (σ (η t))) P.weight P.val :=
    ⟨Q.block,Q.limW,Q.limV,Q.global,Q.mass,Q.orthW,Q.orthE,Q.polar⟩
  let X' : PhysicalCompactTrace fr A E W0 ω v (fun t=>L₂.σ (δ t)) (fun t=>L₂.θ (δ t)) P.weight P.val := by
    rw [time,mass]
    exact X
  exact ⟨P.weight,P.val,X'.block,X'.limW,X'.limV,X'.global,X'.mass,X'.orthW,X'.orthE,X'.polar⟩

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
