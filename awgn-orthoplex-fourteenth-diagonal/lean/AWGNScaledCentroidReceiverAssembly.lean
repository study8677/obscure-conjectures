import AWGNScaledOwnerEntryLimits
import AWGNWeightedBlockAxisSlack

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates coordinates finSum finSum_scale CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_right le_trans)

theorem weighted_raw_forcing_from_entry_limits {n a d : Nat}
    (W : Nat→Fin n→Fin d→R) (Z : Nat→Fin a→Fin d→R)
    (θ : Nat→Fin a→R) (ρ : Nat→Fin n→R)
    (θ0 : ∀ t i,0≤θ t i) (ρp : ∀ t j,0<ρ t j)
    (entry : ∀ i j,RealConverges (fun t=>realAbs (dot (W t j) (Z t i))*θ t i/ρ t j) 0) :
    ∀ j,RealConverges (fun t=>realAbs (dot (coordinates (Z t) (θ t)) (W t j))/ρ t j) 0 := by
  intro j
  let B := fun t=>finSum (fun i=>realAbs (dot (W t j) (Z t i))*θ t i/ρ t j)
  have B0 : RealConverges B 0 := by
    simpa only [AwgnFieldProjection.finSum_zero] using limit_finSum
      (fun t i=>realAbs (dot (W t j) (Z t i))*θ t i/ρ t j) (fun _=>0) (fun i=>entry i j)
  apply scaled_bound_limit_zero _ B B0
  · intro t
    have A := mul_nonneg (realAbs_bounds (dot (coordinates (Z t) (θ t)) (W t j))).1
      (le_of_lt (inverse_positive_of_positive _ (ρp t j)))
    grind only
  · intro t
    have D := abs_sum_of_caps (fun i=>θ t i*dot (W t j) (Z t i))
      (fun i=>θ t i*realAbs (dot (W t j) (Z t i))) (fun i=>by
      rw [site_abs_mul_nonnegative _ _ (θ0 t i)]
      exact AwgnFieldToolkit.le_refl)
    rw [dot_comm,dot_coordinates]
    have V := mul_le_mul_of_nonneg_right D (le_of_lt (inverse_positive_of_positive _ (ρp t j)))
    have E : B t=(finSum (fun i=>θ t i*realAbs (dot (W t j) (Z t i))))*(1/ρ t j) := by
      unfold B
      have eq : (fun i=>realAbs (dot (W t j) (Z t i))*θ t i/ρ t j)=
          (fun i=>(1/ρ t j)*(θ t i*realAbs (dot (W t j) (Z t i)))) := by funext i;grind only
      rw [eq,finSum_scale]
      grind only
    rw [E]
    grind only

theorem scaled_centroid_raw_receiver_from_entry_limits {n a d : Nat}
    (W : Nat→Fin n→Fin d→R) (hw : ∀ t,CoordinateIndependent (W t))
    (Z : Nat→Fin a→Fin d→R) (F : Nat→Fin d→R)
    (θ : Nat→Fin a→R) (s : Nat→R) (o : Fin n→Option (Fin a)) (K C D : R)
    (sp : ∀ t,0<s t) (θp : ∀ t i,0<θ t i) (mass : ∀ t,finSum (θ t)=1)
    (C0 : 0≤C) (D0 : 0≤D)
    (cap : ∀ t i,dot (Z t i) (F t)≤K)
    (external : ∀ t i j,o i=some j→realAbs (dot (W t i) (F t))≤C*s t*(K-dot (Z t j) (F t)))
    (free : ∀ t i,o i=none→realAbs (dot (W t i) (F t))≤D) :
    let ρ := fun t i=>match o i with
      | some j=>θ t j/s t
      | none=>1
    let M := fun t=>coordinates (Z t) (θ t)
    (∀ i j,RealConverges (fun t=>realAbs (axisDefect (W t) i j)*ρ t j/ρ t i) 0) →
    (∀ i j,RealConverges (fun t=>realAbs (dot (W t j) (Z t i))*θ t i/ρ t j) 0) →
    (∀ t,orthogonalResidual (W t) (hw t) (M t)=(fun _=>0)) →
    RealConverges (fun t=>dot (M t) (F t)) 0 := by
  intro ρ M sm rhs bal
  have out t := scaled_receiver_load_from_convex_deficit (W t) (Z t) (F t) o (θ t) (s t) K C D
    (sp t) (θp t) (mass t) C0 D0 (cap t) (external t) (free t)
  have ρp t : ∀ i,0<ρ t i := (out t).1
  have n0 : 0≤(n:R) := nat_real_nonnegative n
  exact scaled_row_balance_vanishing_receiver W hw M F ρ K ((n:R)*C) ((n:R)*D) ρp
    (mul_nonneg n0 C0) (mul_nonneg n0 D0) sm
    (weighted_raw_forcing_from_entry_limits W Z θ ρ (fun t i=>le_of_lt (θp t i)) ρp rhs)
    (fun t=>(out t).2.1) (fun t=>(out t).2.2) bal

theorem weighted_centroid_deficit_dominates_individual {a b d : Nat}
    (X : Fin a→Fin d→R) (Y : Fin b→Fin d→R) (p : Fin a→R) (q : Fin b→R) (K : R)
    (p0 : ∀ i,0≤p i) (q0 : ∀ i,0≤q i) (pm : finSum p=1) (qm : finSum q=1)
    (cap : ∀ i j,dot (X i) (Y j)≤K) :
    let E := K-dot (coordinates X p) (coordinates Y q)
    0≤E ∧ ∀ i j,(p i*q j)*(K-dot (X i) (Y j))≤E := by
  intro E
  let f := fun i j=>(p i*q j)*(K-dot (X i) (Y j))
  have f0 i j : 0≤f i j := mul_nonneg (mul_nonneg (p0 i) (q0 j)) (by have H:=cap i j;grind only)
  have row0 i : 0≤finSum (f i) := AwgnFieldProjection.finSum_nonneg _ (f0 i)
  have Eq : finSum (fun i=>finSum (f i))=E := by
    have row (i : Fin a) : finSum (f i)=K*p i-finSum (fun j=>p i*q j*(1*dot (X i) (Y j))) := by
      have L : f i=(fun j=>(K*p i)*q j-p i*q j*(1*dot (X i) (Y j))) := by funext j;dsimp [f];grind only
      rw [L,AwgnFieldProjection.finSum_sub,finSum_scale,qm]
      grind only
    rw [funext row,AwgnFieldProjection.finSum_sub,finSum_scale,pm,weighted_cross_centroid_score]
    dsimp [E]
    grind only
  rw [←Eq]
  exact ⟨AwgnFieldProjection.finSum_nonneg _ row0,fun i j=>
    le_trans (nonnegative_finSum_term_le _ (f0 i) j) (nonnegative_finSum_term_le _ row0 i)⟩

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
