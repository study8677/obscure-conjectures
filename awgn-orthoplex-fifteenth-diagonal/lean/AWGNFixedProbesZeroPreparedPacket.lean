import AWGNPreparedBlockFromFixedProbeTail
import AWGNPositiveDependencyClosesProbedMerge

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 9500000 in
theorem fixed_probes_zero_prepared_packet {m n d a e k : Nat} (arity : Fin k→Nat)
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin a→CentroidBlock m) (ag : ∀ i,good (A i)) (ai : Function.Injective A)
    (γ : Nat→Fin a→R) (gp : ∀ t i,0<γ t i) (gm : ∀ t,finSum (γ t)=1)
    (rate : ∀ i j,RealConverges (fun t=>s t*s t*zeroSelfDeficit (fun l=>Z t (A l)) K i j*γ t j/γ t i) 0)
    (E : Fin e→Fin d→R)
    (B : (i : Fin k)→Fin (arity i+1)→CentroidBlock m)
    (bg : ∀ i j,good (B i j)) (bd : ∀ i j u,B i j≠A u)
    (v : CentroidBlock m→Fin d→R) (ω : CentroidBlock m→R) (bz : ∀ i j,ω (B i j)=0)
    (l : (i : Fin k)→Fin (arity i+1)→R) (lp : ∀ i j,0<l i j)
    (lz : ∀ i,coordinates (fun j=>v (B i j)) (l i)=(fun _=>0))
    (span : ∀ x : Fin d→R,(∀ i,dot (W0 i) x=0)→(∀ i,dot (E i) x=0)→
      (∀ i j,dot (v (B i j)) x=0)→x=(fun _=>0)) :
    let U := fun t=>coordinates (fun j=>Z t (A j)) (γ t)
    let hw := fr.2.2.2.2.2.2.2.1
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ t i,dot (E i) (orthogonalResidual (W t) (hw t) (U t))=0) →
    (∀ D,good D→RealConverges (fun t=>inv t D) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>inv t D*Z t D j) (v D j)) →
    ∃ τ : Nat→Nat,StrictSteps τ ∧
      ∃ P : PreparedBlockCrossBudget (fun t=>W (τ t)) (fun t=>Z (τ t)) o good
         (fun t=>s (τ t)) K S A (fun t=>γ (τ t)),
      (∀ j,RealConverges (fun t=>orthogonalResidual (fun i=>W (τ t) (P.p i)) (P.hp t) (U (τ t)) j) 0) := by
  intro U hw inv probe iw iv
  obtain ⟨r,p,loc,po,pi,co,_,hp⟩ :=
    selected_union_owner_frame W hw o A (fun i : Fin 0=>Fin.elim0 i) (fun i=>Fin.elim0 i)
  obtain ⟨σ,ss,z,_,_,_,_,_,_,_,_⟩ :=
    positive_dependency_closes_fixed_probe_merge arity W W0 WL Z o good s K H Q S G sp fr
      A ag (fun i j h=>ai h) p loc pi po co hp γ gp gm rate E B bg bd v ω bz l lp lz span probe iw iv
  let Lσ := fun (u : Nat→R) (a : R) (h : RealConverges u a)=>limit_along_strict_steps u a h σ ss
  let fσ := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G σ ss fr
  obtain ⟨J,P,Q⟩ :=
    prepare_block_cross_budget_on_given_owner_cover (fun t=>W (σ t)) (fun t=>Z (σ t)) o good
      (fun t=>s (σ t)) K H Q S G (fun t=>sp (σ t)) fσ A ag ai p loc (fun _ _ h=>pi _ _ h) po
      (fun t=>hp (σ t)) (fun t=>γ (σ t)) (fun t=>gp (σ t)) (fun t=>gm (σ t))
      (fun i j=>Lσ _ _ (rate i j))
  let δ := fun t=>t+J
  have ds : StrictSteps δ := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let τ := fun t=>σ (δ t)
  have ts := strict_steps_compose_sequences σ δ ss ds
  refine ⟨τ,ts,P,fun j=>?_⟩
  have X t : orthogonalResidual (fun i=>W (τ t) (P.p i)) (P.hp t) (U (τ t)) j=
      orthogonalResidual (fun i=>W (σ (δ t)) (p i)) (hp (σ (δ t))) (U (σ (δ t))) j := congrFun (Q t (U (τ t))) j
  simpa only [X] using (limit_along_strict_steps _ _ (z j) δ ds)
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
