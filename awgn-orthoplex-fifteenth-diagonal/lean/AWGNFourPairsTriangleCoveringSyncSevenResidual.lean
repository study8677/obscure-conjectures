import AWGNPairCoveringRebaseUniversalResidual
import AWGNPhysicalTriangleSimplexPacket

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 6900000 in
theorem four_pairs_triangle_covering_sync_sevenResidual {m n : Nat}
    (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (A : Fin 4→Fin 2→CentroidBlock m) (ag : ∀ i j,good (A i j))
    (B : Fin 3→CentroidBlock m) (bg : ∀ i,good (B i))
    (s : Nat→R) (K H Q S G : R) (Qp : 0<Q) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+7)→R)
    (az : ∀ i j,ω (A i j)=0) (on : ∀ i,dot (v (A i 1)) (v (A i 0))<0)
    (mass : ∀ B,good B→ω B+coordSize (v B)=1)
    (l : Fin 3→R) (lp : ∀ i,0<l i) (lm : finSum l=1)
    (lz : coordinates (fun i=>v (B i)) l=(fun _=>0))
    (aff : ∀ c : Fin 3→R,finSum c=0→coordinates (fun i=>v (B i)) c=(fun _=>0)→∀ i,c i=0) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    ∃ τ : Nat→Nat,StrictSteps τ ∧
      Nonempty ((i : Fin 4)→PairCoveringCompactOnUniversalResidual (fun t=>W (τ t)) W0 (fun t=>Z (τ t)) o good
        (A i) (fun t=>s (τ t)) K S v id) ∧
      ∃ P : SimplexCompactCovering (fun t=>W (τ t)) W0 (fun t=>Z (τ t)) o good
        B (fun t=>s (τ t)) K S v id,
        ∃ lam : Nat→Fin 3→R,∃ den : Nat→R,
        (∀ t i,0<lam t i) ∧ (∀ i,RealConverges (fun t=>lam t i) (l i)) ∧ (∀ t,0<den t) ∧
        ∀ t i,P.α t i=lam t i*inv (τ t) (B i)/den t := by
  classical
  intro inv wL vL
  obtain ⟨σ,ss,pk⟩ := physical_synchronous_covering_compact_pairs_universalResidual W W0 WL Z o good A ag s K H Q S G
    Qp fr ω v az on mass wL vL
  let Lσ := fun (Y : Nat→R) (u : R) (h : RealConverges Y u)=>limit_along_strict_steps Y u h σ ss
  let Fσ := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G σ ss fr
  obtain ⟨ζ,zs,P,lam,den,lp',ll',dp',density⟩ :=
    physical_triangle_simplex_covering_with_weights (fun t=>W (σ t)) W0 (fun i j=>Lσ _ _ (WL i j))
      (fun t=>Z (σ t)) o good (fun t=>s (σ t)) K H Q S G Fσ B bg ω v l lp lm lz aff
      (fun D h=>Lσ _ _ (wL D h)) (fun D h j=>Lσ _ _ (vL D h j))
  let τ := fun t=>σ (ζ t)
  let Tp := fun i=>(Classical.choice (pk i)).rebase ζ zs
  let TpB := P.rebase id (fun t=>Nat.lt_succ_self t)
  exact ⟨τ,strict_steps_compose_sequences σ ζ ss zs,⟨Tp⟩,TpB,lam,den,lp',ll',dp',density⟩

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
