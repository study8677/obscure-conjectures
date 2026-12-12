import AWGNActivatedSimplexHeadRetunePreservesHistorySeven
import AWGNNestedMacroCrossDeficitDominates
import AWGNSimplexRegularFirstHistoryFive
import AWGNPhysicalMixedFrameLimitGeometry

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 20000000 in
/-- A repeated absorption keeps a new calibrated history and exposes the stage sequence. -/
theorem activated_head_absorbs_next_single_guard_seven {m n a h : Nat}
    (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K) (sp : ∀ t,0<s t) (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin a→CentroidBlock m) (ag : ∀ i,good (A i)) (ai : Function.Injective A)
    (E : Fin h→Fin (n+7)→R) (ei : CoordinateIndependent E) (ew : ∀ i j,dot (W0 i) (E j)=0)
    (act : ActivatedSimplexGuards W Z o good s K H Q S G fr A E)
    (σ : Nat→Nat) (ss : StrictSteps σ) (q : Nat→R) (qp : ∀ t,0<q t)
    (v : CentroidBlock m→Fin (n+7)→R) (ω : CentroidBlock m→R)
    (D : CentroidBlock m) (dg : good D) (da : ∀ i,D≠A i) (dz : ω D=0)
    (dp : 0<dot (v D) (v D)) (de : ∀ i,dot (E i) (v D)=0)
    (c : R) (cp : 0<c) :
    let τ := fun t=>act.σ (σ t)
    let U := fun t=>coordinates (fun j=>Z (τ t) (A j)) (act.θ (σ t))
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    let x := fun j=> -(c*v D j)
    (∀ j,RealConverges (fun t=>q t*orthogonalResidual (W (τ t)) (fr.2.2.2.2.2.2.2.1 (τ t)) (U t) j) (x j)) →
    (P : Nat→Fin (n+7)→R) →
    (∀ j,RealConverges (fun t=>q t*P t j) (x j)) →
    RealConverges q 0 →
    RelativeScoreTail (fun t=>dot (U t) (Z (τ t) D)) (fun t=>dot (P t) (Z (τ t) D)) K →
    (∀ B,good B→RealConverges (fun t=>inv t B) (ω B)) →
    (∀ B,good B→∀ j,RealConverges (fun t=>inv t B*Z t B j) (v B j)) →
    ∃ J : Nat,∃ next : ActivatedSimplexGuards W Z o good s K H Q S G fr
        (appendReservedOwner A D) (joinVectors E (fun _ : Fin 1=>v D)),
      ∀ t,next.σ t=τ (t+J) := by
  intro τ U inv x glob P own qL rel iw iv
  have ts := strict_steps_compose_sequences act.σ σ act.ss ss
  have zL : RealConverges (fun t=>inv (τ t) D) 0 := by
    simpa only [dz] using limit_along_strict_steps _ _ (iw D dg) τ ts
  have vL j := limit_along_strict_steps _ _ (iv D dg j) τ ts
  have deficit := nested_fine_macro_deficit_limit U (fun t=>Z (τ t) D) P (fun t=>Z (τ t) D) q
    (fun t=>inv (τ t) D) K x (v D) (fun t=>le_of_lt (qp t))
    (fun _=>le_of_lt (compact_weight_positive _ _)) qL zL own vL rel
  have anti : x=(fun j=> -(coordinates (fun _ : Fin 1=>v D) (fun _=>c) j)) := by
    funext j
    simp only [x,coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  have nz : ∃ j,x j≠0 := by
    apply Classical.byContradiction
    intro no
    have z j : v D j=0 := by
      have h : x j=0 := Classical.byContradiction (fun ne=>no ⟨j,ne⟩)
      change -(c*v D j)=0 at h
      have a := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show c≠0 by grind only)
      have b := congrArg (fun y:R=>y*(1/c)) h
      grind only
    have h := dp
    rw [show v D=(fun _=>0) from funext z,AwgnFieldProjection.dot_zero_right] at h
    grind only
  exact activated_simplex_head_retune_preserves_history_seven W W0 WL Z o good s K H Q S G K0 sp fr
    A ag ai E ei ew act σ ss q qp v ω (fun _ : Fin 1=>D) (fun _=>dg)
    (fun _=>da) (fun _=>dz) (one_row_independent_of_positive _ dp) (fun _ _ _=>Subsingleton.elim _ _)
    (fun i _=>de i) x nz (fun _=>c) (fun _=>cp) anti glob (fun _=>deficit) iw iv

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
