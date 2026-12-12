import AWGNTenthAlignedDisjointGuardActivationSixResidual
import AWGNCenteredSimplexRatesRebase

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates joinVectors CoordinateIndependent)
open AwgnBisection (StrictSteps)
open AwgnFieldToolkit (le_of_lt)

set_option maxHeartbeats 16000000 in
theorem aligned_second_singleton_activation_seven {m n a b e : Nat}
    (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin a→CentroidBlock m) (E : Fin e→Fin (n+7)→R)
    (act : ActivatedSimplexGuards W Z o good s K H Q S G fr A E)
    (σ : Nat→Nat) (ss : StrictSteps σ)
    (B : Fin (b+1)→CentroidBlock m) (bg : ∀ i,good (B i)) (bi : Function.Injective B)
    (D : CentroidBlock m) (dg : good D) (db : ∀ i,D≠B i)
    (v : CentroidBlock m→Fin (n+7)→R) (ω : CentroidBlock m→R) (dz : ω D=0)
    (dp : 0<dot (v D) (v D))
    (dep : CoordinateIndependent (fun i : Fin b=>v (B i.succ)))
    (ort : ∀ i : Fin b,dot (v (B i.succ)) (v D)=0)
    (pb : SimplexCompactCovering W W0 Z o good B s K S v id) (bz : pb.weight=0)
    (P : CenteredSimplexPhysicalRates W W0 Z o good B s K H Q S G fr v pb)
    (β : R) (βp : 0<β) (bb : pb.val=(fun j=> -(β*v D j)))
    (sepB : ∀ i j,A i≠B j) (sepD : ∀ i,A i≠D)
    (Eb : ∀ i j : _,dot (E i) (v (B (Fin.succ (j : Fin b))))=0) (Ed : ∀ i,dot (E i) (v D)=0) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ B,good B→RealConverges (fun t=>inv t B) (ω B)) →
    (∀ B,good B→∀ j,RealConverges (fun t=>inv t B*Z t B j) (v B j)) →
    let τ := fun t=>act.σ (σ t)
    let B' := appendReservedOwner B D
    let E' := joinVectors (fun j : Fin b=>v (B j.succ)) (fun _ : Fin 1=>v D)
    ∃ ρ : Nat→Nat,StrictSteps ρ ∧
    ∃ (L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E)
      (R' : ActivatedSimplexGuards W Z o good s K H Q S G fr B' E'),
      (∀ t,L.σ t=τ (ρ t)) ∧ (∀ t,R'.σ t=τ (ρ t)) ∧
      (∀ i j,A i≠B' j) ∧ (∀ i j,dot (E i) (E' j)=0) := by
  intro inv iw iv τ B' E'
  let D₁ : Fin 1→CentroidBlock m := fun _=>D
  have ts : StrictSteps τ := strict_steps_compose_sequences act.σ σ act.ss ss
  let Lτ := fun (u : Nat→R) (c : R) (h : RealConverges u c)=>limit_along_strict_steps u c h τ ts
  let frτ := physical_mixed_frame_along_strict_steps Z W o good s K H Q S G τ ts fr
  have geom := physical_mixed_frame_limit_geometry W W0 WL Z o good s K H Q S G fr
  have norm D (dg : good D) i : dot (W0 i) (v D)=0 := geom.2.1 _ dg _ _ (fun t=>le_of_lt (compact_weight_positive _ _))
    (fun _=>compact_weight_profile_mass _ _) (iv D dg) i
  have ei : CoordinateIndependent E' := AwgnFieldProjection.independent_orthogonal_join _ _ dep
    (one_row_independent_of_positive _ dp) (fun i _=>ort i)
  have ew i j : dot (W0 i) (E' j)=0 := Fin.addCases (motive:=fun j=>dot (W0 i) (E' j)=0)
    (fun j=>by simpa only [E',joinVectors,Fin.addCases_left] using norm _ (bg j.succ) i)
    (fun _=>by simpa only [E',joinVectors,Fin.addCases_right] using norm _ dg i) j
  have ab : Function.Injective B' := append_reserved_owner_injective _ _ bi (fun j=>Ne.symm (db j))
  have an : (pb.rebase τ ts).val=(fun j=> -(coordinates (fun _ : Fin 1=>v D) (fun _=>β) j)) := by
    change pb.val=_
    rw [bb]
    funext j
    simp only [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  obtain ⟨Q⟩ := physical_simplex_first_regular_activation (fun t=>W (τ t)) W0 geom.1 (fun i j=>Lτ _ _ (WL i j))
    (fun t=>Z (τ t)) o good (fun t=>s (τ t)) K H Q S G frτ K0 (fun t=>sp (τ t))
    B D₁ bg (fun _=>dg) ab v (pb.rebase τ ts) bz (P.along τ ts) 0 (fun j : Fin b=>j.succ)
    (fun _=>β) (fun _=>βp) an ei ew (fun _ j=>Lτ _ _ (iv D dg j))
    (fun _=>by simpa only [dz] using Lτ _ _ (iw D dg)) (fun _=>db)
  refine ⟨Q.σ,Q.ss,act.alongSixResidual (fun t=>σ (Q.σ t)) (strict_steps_compose_sequences σ Q.σ ss Q.ss),
    Q.unbaseSixResidual τ ts,(fun _=>rfl),(fun _=>rfl),?_,?_⟩
  · intro i j
    exact Fin.addCases (motive:=fun j=>A i≠B' j)
      (fun j=>by simpa only [B',append_reserved_owner_left] using sepB i j)
      (fun _=>by simpa only [B',append_reserved_owner_right] using sepD i) j
  · intro i j
    exact Fin.addCases (motive:=fun j=>dot (E i) (E' j)=0)
      (fun j=>by simpa only [E',joinVectors,Fin.addCases_left] using Eb i j)
      (fun _=>by simpa only [E',joinVectors,Fin.addCases_right] using Ed i) j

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
