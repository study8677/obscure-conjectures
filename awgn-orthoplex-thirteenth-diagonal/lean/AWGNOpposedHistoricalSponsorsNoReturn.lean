import AWGNPreparedSponsorNoReturn

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates)
open AwgnFieldToolkit (le_of_lt)

theorem negative_vector_dot_right {d : Nat} (a b : Fin d→R) :
    dot a (fun i=> -b i)= -dot a b := by
  rw [show (fun i=> -b i)=(fun i=>(-1:R)*b i) by funext i;grind only,
    dot_scale_right_real]
  grind only

set_option maxHeartbeats 12000000 in
theorem HistoricalCompactOn.noReturnFromOpposedSponsors {m n d a h : Nat}
    {W : Nat→Fin n→Fin d→R}
    {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop}
    {s : Nat→R} {K H Q S G : R} {fr : PhysicalMixedFrameTail Z W o good s K H Q S G}
    {A : Fin a→CentroidBlock m} {E : Fin h→Fin d→R}
    {L : ActivatedSimplexGuards W Z o good s K H Q S G fr A E}
    {W0 : Fin n→Fin d→R} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin d→R} {σ : Nat→Nat}
    (P : HistoricalCompactOn L W0 ω v σ) (sp : ∀ t,0<s t) (D : Fin d→R)
    (plus : HistoricalGuardSponsor (fun t=>W (L.σ (σ t))) (fun t=>Z (L.σ (σ t))) o good
      (fun t=>s (L.σ (σ t))) K S D)
    (minus : HistoricalGuardSponsor (fun t=>W (L.σ (σ t))) (fun t=>Z (L.σ (σ t))) o good
      (fun t=>s (L.σ (σ t))) K S (fun j=> -D j))
    (dp : ∀ i j,plus.atoms i≠A j) (dm : ∀ i j,minus.atoms i≠A j) :
    dot D P.val=0 := by
  by_cases p : dot D P.val≤0
  · exact P.noReturnFromSponsor sp D plus dp p
  · have m : dot (fun j=> -D j) P.val≤0 := by
      rw [AwgnFieldProjection.dot_comm,negative_vector_dot_right,AwgnFieldProjection.dot_comm]
      grind only
    have eq := P.noReturnFromSponsor sp (fun j=> -D j) minus dm m
    rw [AwgnFieldProjection.dot_comm,negative_vector_dot_right,AwgnFieldProjection.dot_comm] at eq
    grind only

theorem finite_exterior_no_return_from_opposed_sponsors {m n d : Nat}
    {W : Nat→Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R} {o : Fin n→CentroidBlock m}
    {good : CentroidBlock m→Prop} {s : Nat→R} {K S : R} {D : Fin d→R}
    (plus : HistoricalGuardSponsor W Z o good s K S D)
    (minus : HistoricalGuardSponsor W Z o good s K S (fun j=> -D j))
    (F : CentroidBlock m) (fg : good F) (dp : ∀ i,F≠plus.atoms i) (dm : ∀ i,F≠minus.atoms i)
    (y : Fin d→R) (yL : ∀ i,RealConverges (fun t=>Z t F i) (y i)) : dot D y=0 := by
  by_cases p : dot D y≤0
  · exact finite_exterior_no_return_from_historical_sponsor plus F fg dp y yL p
  · have m : dot (fun j=> -D j) y≤0 := by
      rw [AwgnFieldProjection.dot_comm,negative_vector_dot_right,AwgnFieldProjection.dot_comm]
      grind only
    have eq := finite_exterior_no_return_from_historical_sponsor minus F fg dm y yL m
    rw [AwgnFieldProjection.dot_comm,negative_vector_dot_right,AwgnFieldProjection.dot_comm] at eq
    grind only

set_option maxHeartbeats 8500000 in
theorem simplex_covering_no_return_from_historical_sponsor {m n d a : Nat}
    {W : Nat→Fin n→Fin d→R} {W0 : Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R} {K S : R}
    {A : Fin a→CentroidBlock m} {v : CentroidBlock m→Fin d→R}
    (p : SimplexCompactCovering W W0 Z o good A s K S v id)
    (D : Fin d→R) (sp : ∀ t,0<s t)
    (H : HistoricalGuardSponsor W Z o good s K S D) (sep : ∀ i j,H.atoms i≠A j)
    (dp : dot D p.val≤0) :
    dot D p.val=0 := by
  let U := fun t=>coordinates (fun i=>Z t (A i)) (p.α t)
  let V := fun t=>coordinates (fun i=>Z t (H.atoms i)) (H.coeff t)
  let P := fun t=>orthogonalResidual (fun i=>W t (p.p i)) (p.h t) (U t)
  let Q := fun t=>orthogonalResidual (fun i=>W t (H.budget.p i)) (H.budget.hp t) (V t)
  let q := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
  have m : RelativeScoreTail (fun t=>dot (U t) (V t)) (fun t=>dot (P t) (Q t)) K :=
    two_prepared_blocks_relative_score W Z o good s sp K S A H.atoms H.goodAtoms sep
      p.α H.coeff H.coeffNonneg H.mass (p.asCrossBudget sp) H.budget
  exact consumed_guard_no_return_from_disjoint_sponsor U V P Q K q H.scale
    (fun _=>le_of_lt (compact_weight_positive _ _)) H.scaleNonneg p.weight p.weightL H.vanishes
    p.val D H.radius H.radiusPos dp p.valL H.rayLimit m

theorem simplex_covering_no_return_from_opposed_sponsors {m n d a : Nat}
    {W : Nat→Fin n→Fin d→R} {W0 : Fin n→Fin d→R} {Z : Nat→CentroidBlock m→Fin d→R}
    {o : Fin n→CentroidBlock m} {good : CentroidBlock m→Prop} {s : Nat→R} {K S : R}
    {A : Fin a→CentroidBlock m} {v : CentroidBlock m→Fin d→R}
    (p : SimplexCompactCovering W W0 Z o good A s K S v id)
    (D : Fin d→R) (sp : ∀ t,0<s t)
    (plus : HistoricalGuardSponsor W Z o good s K S D)
    (minus : HistoricalGuardSponsor W Z o good s K S (fun j=> -D j))
    (dp : ∀ i j,plus.atoms i≠A j) (dm : ∀ i j,minus.atoms i≠A j) :
    dot D p.val=0 := by
  by_cases p0 : dot D p.val≤0
  · exact simplex_covering_no_return_from_historical_sponsor p D sp plus dp p0
  · have m : dot (fun j=> -D j) p.val≤0 := by
      rw [AwgnFieldProjection.dot_comm,negative_vector_dot_right,AwgnFieldProjection.dot_comm]
      grind only
    have eq := simplex_covering_no_return_from_historical_sponsor p (fun j=> -D j) sp minus dm m
    rw [AwgnFieldProjection.dot_comm,negative_vector_dot_right,AwgnFieldProjection.dot_comm] at eq
    grind only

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
