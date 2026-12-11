import AWGNPhysicalOwnRowsCoefficients
import AWGNOneSidedOwnerDominated
import AWGNOwnRowExternalDominated
import AWGNFiniteEnergyEmbedding

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum finSum_le finSum_scale CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left le_trans)

theorem physical_dominated_own_projection_coefficients {m n a r d : Nat}
    (W : Fin n→Fin d→R) (Z : CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m)
    (p : Fin r→Fin n) (hp : ∀ i j,p i=p j→i=j)
    (Ei : CoordinateIndependent (fun i=>W (p i)))
    (A : Fin a→CentroidBlock m) (α θ : Fin a→R) (s H Q c : R)
    (s0 : 0≤s) (H0 : 0≤H) (Q0 : 0≤Q) (_c0 : 0≤c)
    (θ0 : ∀ i,0≤θ i) (dom : ∀ i,θ i≤c*α i) :
    let N := fun D=>centroidRawProfile (Z D)
    let E := fun i=>W (p i)
    let P := 2*(Q*finSum (fun i=>α i*N (A i)))
    (∀ i j,realAbs (axisDefect W i j)≤(H*(s*s))*N (o i)*N (o j)) →
    (∀ i j,realAbs (dot (Z (A i)) (W j))≤(Q*s)*N (A i)*N (o j)) →
    (H*(s*s))*finSum (fun i=>N (o i)*N (o i))≤1/2 →
    ∀ j,realAbs (projectionCoefficients E Ei (coordinates (fun i=>Z (A i)) θ) j)≤
      (c*s*P)*N (o (p j)) := by
  intro N E P gc xc small j
  have Hs := mul_nonneg H0 (mul_nonneg s0 s0)
  have Ns D : 0≤N D := centroid_raw_profile_nonneg _
  have amt := fin_sum_injective_bound p hp (fun i=>N (o i)*N (o i))
    (fun i=>mul_nonneg (Ns _) (Ns _))
  have sm := le_trans (mul_le_mul_of_nonneg_left amt Hs) small
  have axis i j : axisDefect E i j=axisDefect W (p i) (p j) := by
    by_cases h : i=j
    · subst j; simp [axisDefect,E]
    · have h' : p i≠p j := fun h'=>h (hp _ _ h')
      simp [axisDefect,E,h,h']
  have T := (weighted_source_profile E Ei (fun i=>Z (A i)) θ (fun i=>N (A i))
    (fun i=>N (o (p i))) (Q*s) (H*(s*s)) (mul_nonneg Q0 s0) Hs θ0
    (fun i=>Ns (A i)) (fun i=>Ns (o (p i))) (fun i j=>by rw [axis];exact gc (p i) (p j))
    sm (fun i j=>xc i (p j)) j).2
  have U := finSum_le (fun i=>θ i*N (A i)) (fun i=>c*(α i*N (A i))) (fun i=>by
    have M := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (dom i) (Ns (A i))
    grind only)
  rw [finSum_scale] at U
  have V := mul_le_mul_of_nonneg_left U (mul_nonneg (mul_nonneg (by grind only : 0≤(2:R))
    (mul_nonneg Q0 s0)) (Ns (o (p j))))
  dsimp only [P]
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
