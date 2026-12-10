import AWGNPhysicalDominatedOwnProjection
import AWGNDualScaledExteriorCharge

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg le_trans)

set_option maxHeartbeats 800000 in
/-- The corrected source's pointwise own projection error, and its force
on each outside row, retain the original source's relative budget. -/
theorem physical_scaled_own_row_charge {m n a r d : Nat}
    (W : Fin n→Fin d→R) (Z : CentroidBlock m→Fin d→R) (o : Fin n→CentroidBlock m)
    (p : Fin r→Fin n) (hp : ∀ i j,p i=p j→i=j)
    (Ei : CoordinateIndependent (fun i=>W (p i)))
    (A : Fin a→CentroidBlock m) (ρ : Fin r→Fin a) (owner : ∀ i,o (p i)=A (ρ i))
    (good : CentroidBlock m→Prop) (og : ∀ i,good (o i)) (ag : ∀ j,good (A j))
    (α θ : Fin a→R) (K s H Q S G c LA : R)
    (s0 : 0≤s) (H0 : 0≤H) (Q0 : 0≤Q) (S0 : 0≤S) (G0 : 0≤G) (c0 : 0≤c)
    (l0 : 0≤LA) (α0 : ∀ i,0≤α i) (α1 : finSum α=1)
    (θ0 : ∀ i,0≤θ i) (dom : ∀ i,θ i≤c*α i) :
    let N := fun D=>centroidRawProfile (Z D)
    let P := 2*(Q*finSum (fun i=>α i*N (A i)))
    let U := coordinates (fun i=>Z (A i)) α
    let U' := coordinates (fun i=>Z (A i)) θ
    let E := fun i=>W (p i)
    let Rq := orthogonalResidual E Ei U'
    (∀ i,N (A i)≤LA*α i) →
    (∀ i j,realAbs (axisDefect W i j)≤(H*(s*s))*N (o i)*N (o j)) →
    (∀ i j,realAbs (dot (Z (A i)) (W j))≤(Q*s)*N (A i)*N (o j)) →
    (H*(s*s))*finSum (fun i=>N (o i)*N (o i))≤1/2 →
    (∀ i j,o i≠o j→realAbs (axisDefect W i j)≤(G*(s*s))*(K-dot (Z (o i)) (Z (o j)))) →
    (∀ i D,good D→o i≠D→realAbs (dot (W i) (Z D))≤(S*s)*(K-dot (Z (o i)) (Z D))) →
    (∀ D,good D→(∀ i,D≠A i)→∀ i,dot (Z (A i)) (Z D)≤K) →
    (∀ D,good D→(∀ i,D≠A i)→realAbs (dot U' (Z D)-dot Rq (Z D))≤
      (c*(S*s*s*P*LA*(r:R)))*(K-dot U (Z D))) ∧
    (∀ i,(∀ j,o i≠A j)→realAbs (dot (W i) Rq)≤
      (c*s*(S+(G*s*s*P*LA*(r:R))))*(K-dot U (Z (o i)))) := by
  intro N P U U' E Rq own gc xc sm gs xs cap
  have P0 : 0≤P := mul_nonneg (by grind only) (mul_nonneg Q0
    (AwgnFieldProjection.finSum_nonneg _ (fun i=>mul_nonneg (α0 i) (centroid_raw_profile_nonneg _))))
  have cof := physical_dominated_own_projection_coefficients W Z o p hp Ei A α θ s H Q c
    s0 H0 Q0 c0 θ0 dom gc xc sm
  have own' j : N (o (p j))≤LA*α (ρ j) := by rw [owner];exact own _
  have C0 := mul_nonneg (mul_nonneg c0 s0) P0
  have S' := mul_nonneg S0 s0
  have H' := mul_nonneg G0 (mul_nonneg s0 s0)
  constructor
  · intro D dg no
    have B := own_row_projection_dominated_relative_error E Ei (fun i=>Z (A i)) (Z D) ρ α θ
      (fun i=>N (o (p i))) K (c*s*P) (S*s) LA C0 S' l0 α0 α1
      (cap D dg no) own' cof (fun j=>by
        have ds : o (p j)≠D := by rw [owner];exact Ne.symm (no _)
        have E := xs (p j) D dg ds
        rwa [owner] at E)
    change realAbs (dot U' (Z D)-dot Rq (Z D))≤_ at B
    exact le_trans B (by grind only)
  · intro i no
    have B := own_row_external_axis_scaled_dominated_relative E Ei (fun j=>Z (A j)) (Z (o i)) (W i)
      ρ α θ (fun j=>N (o (p j))) K (c*s*P) (S*s) (G*(s*s)) LA c
      C0 S' H' l0 α0 θ0 dom α1 (cap _ (og i) no) own' cof
      (fun j=>by rw [dot_comm (Z (A j))];exact xs i (A j) (ag j) (no j)) (fun j=>by
        have ne : i≠p j := fun h=>no (ρ j) (by rw [h,owner])
        have B := gs i (p j) (by rw [owner];exact no _)
        rw [owner,dot_comm (Z (o i))] at B
        have eq : axisDefect W i (p j)= -(dot (W i) (W (p j))) := by simp [axisDefect,ne];grind only
        rw [eq] at B
        have Eq : realAbs (-(dot (W i) (W (p j))))=realAbs (dot (W i) (W (p j))) := by
          unfold realAbs;split <;> split <;> grind only
        rwa [Eq] at B)
    change realAbs (dot (W i) Rq)≤_ at B
    exact le_trans B (by grind only)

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
