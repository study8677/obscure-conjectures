import AWGNWeightedDeficitRowBudget
import AWGNCompanionFrameScoreAssembly

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot finSum finSum_scale)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

theorem scaled_owned_correction_charge {n m : Nat}
    (owner : Fin n→Fin m) (w g : Fin m→R) (x y : Fin n→R)
    (s a G h D : R) (_s0 : 0≤s) (a0 : 0≤a) (G0 : 0≤G) (h0 : 0≤h)
    (w0 : ∀ i,0≤w i) (g0 : ∀ i,0≤g i)
    (gap : finSum (fun i=>w i*g i)=D)
    (cx : ∀ i,s*realAbs (x i)≤a*w (owner i))
    (cy : ∀ i,realAbs (y i)≤(G*(s*h))*g (owner i)) :
    realAbs (finSum (fun i=>x i*y i))≤((n:R)*G*a*h)*D := by
  have met i : w (owner i)*g (owner i)≤D := by
    have E := finite_sum_entry_le (fun i=>w i*g i) (fun i=>mul_nonneg (w0 i) (g0 i)) (owner i)
    rwa [gap] at E
  have each i : realAbs (x i*y i)≤G*a*h*D := by
    have T := abs_product_of_caps _ _ _ _ (AwgnFieldToolkit.le_refl (a:=realAbs (x i))) (cy i)
    have L := mul_le_mul_of_nonneg_right (cx i)
      (mul_nonneg (mul_nonneg G0 h0) (g0 (owner i)))
    have M := mul_le_mul_of_nonneg_left (met i) (mul_nonneg (mul_nonneg G0 a0) h0)
    exact le_trans T (by grind only)
  have Z := abs_sum_of_caps _ _ each
  rw [finSum_const_real] at Z
  exact le_trans Z (by grind only)

theorem scaled_owned_correction_against_receiver {n m d : Nat}
    (X : Fin m→Fin d→R) (W : Fin n→Fin d→R) (z : Fin d→R)
    (owner : Fin n→Fin m) (w : Fin m→R) (c : Fin n→R)
    (s a S K : R) (s0 : 0≤s) (a0 : 0≤a) (S0 : 0≤S)
    (w0 : ∀ j,0≤w j) (mass : finSum w=1)
    (cap : ∀ j,dot (X j) z≤K)
    (budget : ∀ i,s*realAbs (c i)≤a*w (owner i))
    (row : ∀ i,realAbs (dot (W i) z)≤(S*s)*(K-dot (X (owner i)) z)) :
    realAbs (dot (AwgnFieldProjection.coordinates W c) z)≤
      ((n:R)*S*a)*(K-dot (AwgnFieldProjection.coordinates X w) z) := by
  let g := fun i=>K-dot (X i) z
  have g0 i : 0≤g i := by dsimp [g];have H:=cap i;grind only
  have gap : finSum (fun i=>w i*g i)=K-dot (AwgnFieldProjection.coordinates X w) z := by
    have E : (fun i=>w i*g i)=(fun i=>K*w i-w i*dot z (X i)) := by
      funext i
      rw [AwgnFieldProjection.dot_comm z]
      dsimp [g]
      grind only
    rw [E,AwgnFieldProjection.finSum_sub,finSum_scale,mass,←AwgnFieldProjection.dot_coordinates]
    rw [AwgnFieldProjection.dot_comm z]
    grind only
  rw [AwgnFieldProjection.dot_comm,AwgnFieldProjection.dot_coordinates]
  have H : ∀ i,realAbs (dot z (W i))≤(S*(s*1))*g (owner i) := by
    intro i
    rw [AwgnFieldProjection.dot_comm z]
    have U := row i
    dsimp [g] at *
    grind only
  have RS := scaled_owned_correction_charge owner w g c (fun i=>dot z (W i)) s a S 1 _ s0 a0 S0
    (by grind only) w0 g0 gap budget H
  exact le_trans RS (by grind only)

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
