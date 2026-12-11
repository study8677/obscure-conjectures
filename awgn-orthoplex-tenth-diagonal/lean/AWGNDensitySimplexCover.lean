import AWGNPhysicalGeneralSimplexCovering
import AWGNPhysicalCenteredSimplexPacketFive

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnBisection (StrictSteps)

structure DensitySimplexCover {m n d k : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K S : R) (A : Fin (k+1)→CentroidBlock m)
    (v : CentroidBlock m→Fin d→R) (l : Fin (k+1)→R) (τ : Nat→Nat) where
  pk : SimplexCompactCovering W W0 Z o good A s K S v τ
  lam : Nat→Fin (k+1)→R
  den : Nat→R
  lp : ∀ t i,0<lam t i
  ll : ∀ i,RealConverges (fun t=>lam t i) (l i)
  dp : ∀ t,0<den t
  formula : ∀ t i,pk.α t i=lam t i*compactSiteWeight (fun _ : Fin 1=>Z (τ t) (A i)) 0/den t

def DensitySimplexCover.rebase {m n d k : Nat}
    {W : Nat→Fin n→Fin d→R} {W0 : Fin n→Fin d→R}
    {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K S : R} {A : Fin (k+1)→CentroidBlock m}
    {v : CentroidBlock m→Fin d→R} {l : Fin (k+1)→R} {τ : Nat→Nat}
    (P : DensitySimplexCover W W0 Z o good s K S A v l τ) (σ : Nat→Nat) (ss : StrictSteps σ) :
    DensitySimplexCover (fun t=>W (τ (σ t))) W0 (fun t=>Z (τ (σ t))) o good
      (fun t=>s (τ (σ t))) K S A v l id :=
  ⟨P.pk.rebase σ ss,(fun t=>P.lam (σ t)),(fun t=>P.den (σ t)),(fun t=>P.lp (σ t)),
    (fun i=>limit_along_strict_steps _ _ (P.ll i) σ ss),(fun t=>P.dp (σ t)),(fun t=>P.formula (σ t))⟩

theorem physical_density_simplex_cover {m n d k : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (B : Fin (k+1)→CentroidBlock m) (bg : ∀ i,good (B i))
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R)
    (l : Fin (k+1)→R) (lp : ∀ i,0<l i) (lm : finSum l=1)
    (lz : coordinates (fun i=>v (B i)) l=(fun _=>0))
    (aff : ∀ c : Fin (k+1)→R,finSum c=0→coordinates (fun i=>v (B i)) c=(fun _=>0)→∀ i,c i=0)
    (iw : ∀ D,good D→RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D,good D→∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j)) :
    ∃ τ : Nat→Nat,StrictSteps τ ∧ Nonempty (DensitySimplexCover W W0 Z o good s K S B v l τ) := by
  obtain ⟨τ,ts,P,lam,den,lP,ll,dP,form⟩ :=
    physical_general_simplex_covering_with_weights W W0 WL Z o good s K H Q S G fr B bg ω v l lp lm lz aff iw iv
  exact ⟨τ,ts,⟨⟨P,lam,den,lP,ll,dP,form⟩⟩⟩

theorem DensitySimplexCover.centered {m n d k : Nat}
    {W : Nat→Fin n→Fin d→R} {W0 : Fin n→Fin d→R}
    {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {A : Fin (k+1)→CentroidBlock m}
    {v : CentroidBlock m→Fin d→R} {l : Fin (k+1)→R}
    (P : DensitySimplexCover W W0 Z o good s K S A v l id)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (ag : ∀ i,good (A i)) (wz : P.pk.weight=0)
    (lp : ∀ i,0<l i) (lm : finSum l=1) (lz : coordinates (fun i=>v (A i)) l=(fun _=>0))
    (iv : ∀ i j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t (A i)) 0*Z t (A i) j) (v (A i) j)) :
    Nonempty (CenteredSimplexPhysicalRates W W0 Z o good A s K H Q S G fr v P.pk) :=
  physical_divergent_density_simplex_centered_rates W W0 WL Z o good A ag s K H Q S G fr v P.pk wz
    P.lam l P.den lp lm lz P.lp P.dp P.ll P.formula iv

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
