import AWGNFourteenthSecondaryDependencyRoutesSevenResidual
import AWGNBoundaryThreeSupportRoutes

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnBisection (StrictSteps)

def LowOneGuardInitialActivationSevenResidual.secondOpposedSupport {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowOneGuardInitialActivationSevenResidual B i j d P y) (l : Fin B.b) : Prop :=
    ∃ (σ : Nat→Nat) (_ss : StrictSteps σ) (Ω : R) (x : Fin (n+7)→R)
      (D : PreparedBlockCrossBudget (fun t=>P.W (H.stage.σ (σ t))) (fun t=>Z (H.stage.σ (σ t))) P.o
        (fun D=>D∈base) (fun t=>s (H.stage.σ (σ t))) K P.S (B.activatesOneSites i d) (fun t=>H.stage.θ (σ t))),
      let ρ := fun t=>H.stage.σ (σ t)
      let U := fun t=>coordinates (fun u=>Z (ρ t) (B.activatesOneSites i d u)) (H.stage.θ (σ t))
      let pr := fun t=>orthogonalResidual (fun u=>P.W (ρ t) (D.p u)) (D.hp t) (U t)
      let w := fun t=>compactSiteWeight (fun _ : Fin 1=>pr t) 0
      Ω+coordSize x=1 ∧ RealConverges w Ω ∧ (∀ l,RealConverges (fun t=>w t*pr t l) (x l)) ∧
      (∀ l,RealConverges (fun t=>w t*orthogonalResidual (P.W (ρ t)) (P.frame.2.2.2.2.2.2.2.1 (ρ t)) (U t) l) (x l)) ∧
      (∀ a,dot (P.W0 a) x=0) ∧ (∀ a,dot (B.activatesOneProbes i d a) x=0) ∧
      (∀ a : Fin (B.k j),dot (v (B.A j a.succ)) x=0) ∧
      (∀ D,D∈base→(∀ u,D≠B.activatesOneSites i d u)→ω D=0→dot (v D) x≤0) ∧
      let q := (P.cov j).pk.val
      let e := v (B.D l)
      (Ω=0 ∧ (P.cov j).pk.weight=0 ∧ ∃ c:R,0<c ∧ ∀ j,x j+c*q j=0) ∨
      (Ω=0 ∧ ∃ c:R,0<c ∧ ∀ j,x j+c*e j=0) ∨
      ((P.cov j).pk.weight=0 ∧ ∃ c:R,0<c ∧ ∀ j,q j+c*e j=0)

theorem LowOneGuardInitialActivationSevenResidual.secondary_boundary_routes {m n f h : Nat} {base : List (CentroidBlock m)}
    {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+7)→R}
    {B : FourteenthLowFamilyLabelsSevenResidual (f:=f) base ω v h} {i j : Fin B.q} {d : Fin B.b}
    {Z : Nat→CentroidBlock m→Fin (n+7)→R} {s : Nat→R} {K : R}
    {P : FourteenthVariableSimplexFrameSevenResidual (fun D=>D∈base) Z s K B.A ω v B.l} {y : Fin f→Fin (n+7)→R}
    (H : LowOneGuardInitialActivationSevenResidual B i j d P y) (l : Fin B.b)
    (dep : H.secondBoundaryDependence l) : H.secondOpposedSupport l := by
  classical
  obtain ⟨σ,ss,Ω,x,D,xM,wL,xL,xG,xW,xE,xT,pol,g,a,b,g0,a0,b0,ab,az,bz,bd,rel⟩ := dep
  have xn (oz : Ω=0) : ∃ j,x j≠0 := by
    apply Classical.byContradiction
    intro no
    have Z : x=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun h=>no ⟨j,h⟩))
    rw [oz,Z] at xM
    simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at xM
    grind only
  have three := boundary_three_support_routes x (P.cov j).pk.val (v (B.D l))
    Ω (P.cov j).pk.weight g a b g0 a0 b0 ab az bz xn
    (physical_covering_val_nonzero_of_weight_zero (P.cov j).pk) bd rel
  exact ⟨σ,ss,Ω,x,D,xM,wL,xL,xG,xW,xE,xT,pol,three⟩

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
