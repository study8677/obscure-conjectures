import AWGNDensitySimplexCover
import AWGNFiniteSubsequenceSynchronization

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 6000000 in
theorem physical_synchronous_density_simplex_family {m n d q : Nat} (a : Fin q→Nat)
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : (i : Fin q)→Fin (a i+1)→CentroidBlock m) (ag : ∀ i j,good (A i j))
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin d→R)
    (l : (i : Fin q)→Fin (a i+1)→R) (lp : ∀ i j,0<l i j) (lm : ∀ i,finSum (l i)=1)
    (lz : ∀ i,coordinates (fun j=>v (A i j)) (l i)=(fun _=>0))
    (aff : ∀ i (c : Fin (a i+1)→R),finSum c=0→coordinates (fun j=>v (A i j)) c=(fun _=>0)→∀ j,c j=0)
    (iw : ∀ D,good D→RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D))
    (iv : ∀ D,good D→∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v D j)) :
    ∃ τ,StrictSteps τ ∧ ∀ i,Nonempty (DensitySimplexCover W W0 Z o good s K S (A i) v (l i) τ) := by
  apply finite_synchronous_strict_subsequence
    (fun i τ=>Nonempty (DensitySimplexCover W W0 Z o good s K S (A i) v (l i) τ))
  · intro i σ ss
    let L := fun (f : Nat→R) (a : R) (h : RealConverges f a)=>limit_along_strict_steps f a h σ ss
    obtain ⟨τ,ts,⟨P⟩⟩ := physical_density_simplex_cover
      (fun t=>W (σ t)) W0 (fun i j=>L _ _ (WL i j)) (fun t=>Z (σ t)) o good (fun t=>s (σ t)) K H Q S G
      (physical_mixed_frame_along_strict_steps Z W o good s K H Q S G σ ss fr)
      (A i) (ag i) ω v (l i) (lp i) (lm i) (lz i) (aff i)
      (fun D h=>L _ _ (iw D h)) (fun D h j=>L _ _ (iv D h j))
    exact ⟨τ,ts,⟨⟨⟨P.pk.r,P.pk.p,P.pk.loc,P.pk.po,P.pk.cover,P.pk.h,P.pk.α,P.pk.ap,P.pk.am,P.pk.major,P.pk.major0,P.pk.majorN,P.pk.majorL,P.pk.e,P.pk.b,P.pk.coef,P.pk.e0,P.pk.eL,P.pk.b0,P.pk.bL,P.pk.coef0,P.pk.coefL,P.pk.budget,P.pk.ext,P.pk.axis,P.pk.weight,P.pk.val,P.pk.weight0,P.pk.weightL,P.pk.valL,P.pk.mass,P.pk.Wval,P.pk.Aval⟩,P.lam,P.den,P.lp,P.ll,P.dp,P.formula⟩⟩⟩
  · intro i σ τ ts h
    obtain ⟨P⟩ := h
    let P' := P.rebase τ ts
    exact ⟨⟨⟨P'.pk.r,P'.pk.p,P'.pk.loc,P'.pk.po,P'.pk.cover,P'.pk.h,P'.pk.α,P'.pk.ap,P'.pk.am,P'.pk.major,P'.pk.major0,P'.pk.majorN,P'.pk.majorL,P'.pk.e,P'.pk.b,P'.pk.coef,P'.pk.e0,P'.pk.eL,P'.pk.b0,P'.pk.bL,P'.pk.coef0,P'.pk.coefL,P'.pk.budget,P'.pk.ext,P'.pk.axis,P'.pk.weight,P'.pk.val,P'.pk.weight0,P'.pk.weightL,P'.pk.valL,P'.pk.mass,P'.pk.Wval,P'.pk.Aval⟩,P'.lam,P'.den,P'.lp,P'.ll,P'.dp,P'.formula⟩⟩
end AwgnCompletion

open Lean in
run_cmd do
  let env := (←getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
