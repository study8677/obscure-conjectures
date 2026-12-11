import AWGNTenthOneFreeGuardGeometry

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 13000000 in
theorem TwoPairsThreeRegularDivergentPacket.compact_historical_free_guard_lane {m n f : Nat}
    {base : List (CentroidBlock m)} {ω : CentroidBlock m→R} {v : CentroidBlock m→Fin (n+5)→R}
    {L : TwoPairsThreeRegularLabels base ω v} {F : Fin f→CentroidBlock m} {y : Fin f→Fin (n+5)→R}
    {Z : Nat→CentroidBlock m→Fin (n+5)→R} {s : Nat→R} {K : R}
    (P : TwoPairsThreeRegularDivergentPacket base ω v L F y Z s K)
    (sp : ∀ t,0<s t) (r q : Fin 2) (rq : r≠q) (zq : (P.pk q).weight=0)
    (H : ThreeGuardPreparedMacro P r) (i j l : Fin 3)
    (hi : ∃ k,H.pick k=i) (hj : ∀ k,H.pick k≠j) (hl : ∀ k,H.pick k≠l)
    (coef : R) (coefP : 0<coef) (qRep : ∀ t,(P.pk q).val t= -(coef*v (L.D j) t))
    (geom : ∀ x : Fin (n+5)→R,
      (∀ k,dot (P.W0 k) x=0)→(∀ k,dot (v (L.A k 0)) x=0)→
      dot (v (L.D i)) x=0→dot (v (L.D j)) x=0→dot (v (L.D l)) x≤0→
      ∃ c:R,0≤c ∧ ∀ t,x t= -(c*v (L.D l) t)) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧ ∃ Ω : R, ∃ x : Fin (n+5)→R,
    ∃ B : PreparedBlockCrossBudget (fun t=>P.W (H.ρ (σ t))) (fun t=>Z (H.ρ (σ t))) P.o
        (fun D=>D∈base) (fun t=>s (H.ρ (σ t))) K P.Sa H.A (fun t=>H.α (σ t)),
    let U := fun t=>coordinates (fun i=>Z (H.ρ (σ t)) (H.A i)) (H.α (σ t))
    let Q := fun t=>orthogonalResidual (fun i=>P.W (H.ρ (σ t)) (B.p i)) (B.hp t) (U t)
    let κ := fun t=>compactSiteWeight (fun _ : Fin 1=>Q t) 0
    let norm := fun t=>orthogonalResidual (P.W (H.ρ (σ t))) (P.frame.2.2.2.2.2.2.2.1 (H.ρ (σ t))) (U t)
    RealConverges κ Ω ∧
    (∀ j,RealConverges (fun t=>κ t*Q t j) (x j)) ∧
    (∀ j,RealConverges (fun t=>κ t*norm t j) (x j)) ∧ Ω+coordSize x=1 ∧
    (∃ c:R,0≤c ∧ ∀ t,x t= -(c*v (L.D l) t)) := by
  obtain ⟨σ,ss,Ω,x,B,wL,xL,xG,mass,xW,xA,xD,pol,guard⟩ := P.compact_historical_lane sp r q rq zq H
  have jp : dot (v (L.D j)) x≤0 :=
    pol _ (L.dm j) (H.dis _ (L.ad j r) (fun k h=>hj k ((L.di h).symm))) (L.dz j)
  have lp : dot (v (L.D l)) x≤0 :=
    pol _ (L.dm l) (H.dis _ (L.ad l r) (fun k h=>hl k ((L.di h).symm))) (L.dz l)
  have j0 : dot (v (L.D j)) x=0 := by
    have E : (P.pk q).val=(fun t=>(-coef)*v (L.D j) t) := funext (fun t=>by rw [qRep];grind only)
    rw [E,dot_scale_right_real,dot_comm x] at guard
    by_cases z : dot (v (L.D j)) x=0
    · exact z
    · have T : 0< -dot (v (L.D j)) x := by grind only
      have A := AwgnFieldToolkit.mul_pos coefP T
      grind only
  obtain ⟨k,hk⟩ := hi
  have i0 : dot (v (L.D i)) x=0 := by rw [←hk];exact xD k
  exact ⟨σ,ss,Ω,x,B,wL,xL,xG,mass,geom x xW xA i0 j0 lp⟩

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
