import AWGNRetainedSimplexLastActivationWithDisjointSponsors

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnBisection (StrictSteps)

structure HistoricalGuardSponsor {m n d : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→CentroidBlock m→Fin d→R)
    (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop) (s : Nat→R)
    (K S : R) (D : Fin d→R) where
  arity : Nat
  atoms : Fin arity→CentroidBlock m
  goodAtoms : ∀ i,good (atoms i)
  coeff : Nat→Fin arity→R
  coeffNonneg : ∀ t i,0≤coeff t i
  mass : ∀ t,finSum (coeff t)=1
  budget : PreparedBlockCrossBudget W Z o good s K S atoms coeff
  scale : Nat→R
  scaleNonneg : ∀ t,0≤scale t
  vanishes : RealConverges scale 0
  radius : R
  radiusPos : 0<radius
  rayLimit : ∀ j,RealConverges (fun t=>scale t*orthogonalResidual (fun i=>W t (budget.p i)) (budget.hp t)
    (coordinates (fun i=>Z t (atoms i)) (coeff t)) j) (-(radius*D j))

def HistoricalGuardSponsor.along {m n d : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R}
    {K S : R} {D : Fin d→R}
    (H : HistoricalGuardSponsor W Z o good s K S D) (σ : Nat→Nat) (ss : StrictSteps σ) :
    HistoricalGuardSponsor (fun t=>W (σ t)) (fun t=>Z (σ t)) o good (fun t=>s (σ t)) K S D where
  arity := H.arity
  atoms := H.atoms
  goodAtoms := H.goodAtoms
  coeff := fun t=>H.coeff (σ t)
  coeffNonneg := fun t=>H.coeffNonneg (σ t)
  mass := fun t=>H.mass (σ t)
  budget := H.budget.alongPreparedFamily σ ss
  scale := fun t=>H.scale (σ t)
  scaleNonneg := fun t=>H.scaleNonneg (σ t)
  vanishes := limit_along_strict_steps _ _ H.vanishes σ ss
  radius := H.radius
  radiusPos := H.radiusPos
  rayLimit := fun j=>limit_along_strict_steps _ _ (H.rayLimit j) σ ss

def HistoricalGuardSponsor.alongEq {m n d : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R}
    {K S : R} {D : Fin d→R}
    (H : HistoricalGuardSponsor W Z o good s K S D) (σ ρ : Nat→Nat) (ss : StrictSteps σ)
    (eq : ∀ t,σ t=ρ t) :
    HistoricalGuardSponsor (fun t=>W (ρ t)) (fun t=>Z (ρ t)) o good (fun t=>s (ρ t)) K S D where
  arity := H.arity
  atoms := H.atoms
  goodAtoms := H.goodAtoms
  coeff := fun t=>H.coeff (ρ t)
  coeffNonneg := fun t=>H.coeffNonneg (ρ t)
  mass := fun t=>H.mass (ρ t)
  budget := H.budget.alongPreparedFamily ρ (fun t=>by simpa only [←eq] using ss t)
  scale := fun t=>H.scale (ρ t)
  scaleNonneg := fun t=>H.scaleNonneg (ρ t)
  vanishes := limit_along_strict_steps _ _ H.vanishes ρ (fun t=>by simpa only [←eq] using ss t)
  radius := H.radius
  radiusPos := H.radiusPos
  rayLimit := fun j=>limit_along_strict_steps _ _ (H.rayLimit j) ρ (fun t=>by simpa only [←eq] using ss t)

noncomputable def HistoricalGuardSponsor.ofCover {m n d a : Nat}
    {W : Nat→Fin n→Fin d→R} {W0 : Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R} {K S : R}
    {A : Fin a→CentroidBlock m} {v : CentroidBlock m→Fin d→R}
    (p : SimplexCompactCovering W W0 Z o good A s K S v id)
    (ag : ∀ i,good (A i)) (sp : ∀ t,0<s t)
    (D : Fin d→R) (c : R) (cp : 0<c)
    (pz : p.weight=0) (x : p.val=(fun j=> -(c*D j))) :
    HistoricalGuardSponsor W Z o good s K S D where
  arity := a
  atoms := A
  goodAtoms := ag
  coeff := p.α
  coeffNonneg := fun t i=>AwgnFieldToolkit.le_of_lt (p.ap t i)
  mass := p.am
  budget := p.asCrossBudget sp
  scale := fun t=>compactSiteWeight (fun _ : Fin 1=>orthogonalResidual (fun i=>W t (p.p i)) (p.h t)
    (coordinates (fun i=>Z t (A i)) (p.α t))) 0
  scaleNonneg := fun _=>AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _)
  vanishes := pz ▸ p.weightL
  radius := c
  radiusPos := cp
  rayLimit := fun j=>by rw [←congrFun x j]; exact p.valL j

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
