import AWGNScaledOwnedCorrectionCharge
import AWGNMergeOwnProjectionRepresentation

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum finSum_scale)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left le_trans)

theorem convex_deficit_identity_receiver {m d : Nat}
    (X : Fin m→Fin d→R) (z : Fin d→R) (w : Fin m→R) (K : R)
    (mass : finSum w=1) :
    finSum (fun i=>w i*(K-dot (X i) z))=K-dot (coordinates X w) z := by
  have E : (fun i=>w i*(K-dot (X i) z))=(fun i=>K*w i-w i*dot z (X i)) := by
    funext i
    rw [dot_comm z]
    grind only
  rw [E,AwgnFieldProjection.finSum_sub,finSum_scale,mass,←AwgnFieldProjection.dot_coordinates,dot_comm z]
  grind only

theorem convex_owner_axis_sharp {m d : Nat}
    (X : Fin m→Fin d→R) (z e : Fin d→R) (w : Fin m→R) (K b : R)
    (w0 : ∀ i,0≤w i) (mass : finSum w=1)
    (bound : ∀ i,realAbs (dot e (X i))≤b*(K-dot (X i) z)) :
    realAbs (dot e (coordinates X w))≤b*(K-dot (coordinates X w) z) := by
  rw [AwgnFieldProjection.dot_coordinates,←convex_deficit_identity_receiver X z w K mass,←finSum_scale]
  apply abs_sum_of_caps
  intro i
  rw [site_abs_mul_nonnegative _ _ (w0 i)]
  have h := mul_le_mul_of_nonneg_left (bound i) (w0 i)
  grind only

theorem sharp_merged_exterior_axis {n m d : Nat}
    (X : Fin m→Fin d→R) (W : Fin n→Fin d→R) (z e : Fin d→R)
    (owner : Fin n→Fin m) (w : Fin m→R) (c : Fin n→R)
    (s a S G K : R) (s0 : 0≤s) (a0 : 0≤a) (G0 : 0≤G)
    (w0 : ∀ j,0≤w j) (mass : finSum w=1)
    (cap : ∀ j,dot (X j) z≤K)
    (budget : ∀ i,s*realAbs (c i)≤a*w (owner i))
    (axis : ∀ j,realAbs (dot e (X j))≤(S*s)*(K-dot (X j) z))
    (gram : ∀ i,realAbs (dot e (W i))≤(G*(s*s))*(K-dot (X (owner i)) z)) :
    let U := coordinates X w
    let P := fun j=>U j-coordinates W c j
    realAbs (dot e P)≤(s*(S+(n:R)*G*a))*(K-dot U z) := by
  intro U P
  have A : realAbs (dot e U)≤(S*s)*(K-dot U z) :=
    convex_owner_axis_sharp X z e w K (S*s) w0 mass axis
  have g0 i : 0≤K-dot (X i) z := by have A:=cap i;grind only
  have C := scaled_owned_correction_charge owner w (fun i=>K-dot (X i) z) c (fun i=>dot e (W i))
    s a G s _ s0 a0 G0 s0 w0 g0 (convex_deficit_identity_receiver X z w K mass) budget gram
  rw [←AwgnFieldProjection.dot_coordinates] at C
  change realAbs (dot e (fun j=>U j-coordinates W c j))≤_
  rw [AwgnFieldProjection.dot_sub]
  have L := realAbs_bounds (dot e U)
  have Rr := realAbs_bounds (dot e (coordinates W c))
  unfold realAbs
  split <;> grind only

theorem sharp_merged_exterior_score {n m d : Nat}
    (X : Fin m→Fin d→R) (W : Fin n→Fin d→R) (z : Fin d→R)
    (owner : Fin n→Fin m) (w : Fin m→R) (c : Fin n→R)
    (s a S K : R) (s0 : 0≤s) (a0 : 0≤a) (S0 : 0≤S)
    (w0 : ∀ j,0≤w j) (mass : finSum w=1)
    (cap : ∀ j,dot (X j) z≤K)
    (budget : ∀ i,s*realAbs (c i)≤a*w (owner i))
    (row : ∀ i,realAbs (dot (W i) z)≤(S*s)*(K-dot (X (owner i)) z)) :
    let U := coordinates X w
    let P := fun j=>U j-coordinates W c j
    dot U z≤K ∧ realAbs (dot U z-dot P z)≤((n:R)*S*a)*(K-dot U z) := by
  intro U P
  refine ⟨centroid_dot_cap _ _ _ _ mass w0 cap,?_⟩
  have C := scaled_owned_correction_against_receiver X W z owner w c s a S K s0 a0 S0 w0 mass cap budget row
  have V : dot U z-dot P z=dot (coordinates W c) z := by
    unfold P
    rw [dot_comm (fun j=>U j-coordinates W c j) z,AwgnFieldProjection.dot_sub,dot_comm z U,dot_comm z (coordinates W c)]
    grind only
  rw [V]
  exact C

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
