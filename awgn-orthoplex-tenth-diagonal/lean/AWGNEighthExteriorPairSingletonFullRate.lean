import AWGNPairSingletonTwoColumnLift
import AWGNEighthExteriorAntipodalPairSingletonMerge
import AWGNNormalizedPhysicalPairPacket

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)

set_option maxHeartbeats 1750000 in
theorem eighth_pair_singleton_fixed_probe_full_rate {n d : Nat}
    (W : Nat→Fin n→Fin d→R) (hW : ∀ t,CoordinateIndependent (W t))
    (A : Nat→Fin 2→Fin d→R) (D : Nat→Fin d→R) (α : Nat→Fin 2→R) (s w z : Nat→R)
    (e p q : Fin d→R) (wp : ∀ t,0<w t) (zp : ∀ t,0<z t) (am : ∀ t,finSum (α t)=1)
    (ep : 0<dot e e) (qp : 0<dot q q) (eq : dot e q=0)
    (ant : ∃ a b:R,0<a ∧ 0<b ∧ ∀ j,a*p j+b*q j=0)
    (PA : normalizedPhysicalPairPacket W hW A s α w e p)
    (DL : ∀ j,RealConverges (fun t=>z t*orthogonalResidual (W t) (hW t) (D t) j) (q j)) :
    ∃ c:R,0<c ∧ ∃ J : Nat,∃ θ : Nat→Fin 2→R,∃ r : Nat→R,
      (∀ t,0<r t) ∧ RealConverges (fun t=>w (t+J)*r t/z (t+J)) c ∧
      (∀ t,finSum (θ t)=1) ∧
      (∀ t i,0<θ t i ∧ α (t+J) i/2≤θ t i ∧ θ t i≤2*α (t+J) i) ∧
      let Y := fun t=>orthogonalResidual (W (t+J)) (hW (t+J))
        (fun j=>coordinates (A (t+J)) (θ t) j+r t*D (t+J) j)
      (∀ t,dot e (Y t)=0 ∧ dot q (Y t)=0) ∧
      (∀ j,RealConverges (fun t=>w (t+J)*Y t j) 0) := by
  obtain ⟨c,cp,hant⟩ := antipodal_positive_pair_ratio p q ant
  obtain ⟨ap,xL,_,_,δ,_,dL,room⟩ := PA
  let F := fun t i=>orthogonalResidual (W t) (hW t) (A t i)
  let G := fun t=>orthogonalResidual (W t) (hW t) (D t)
  let v := fun j=>e j/dot e e
  let b := 1/dot e e
  have b0 : 0<b := inverse_positive_of_positive _ ep
  have vb : v=(fun j=>b*e j) := by
    funext i
    dsimp [v,b]
    grind only
  have vq : dot v q=0 := by
    rw [vb,dot_scale_left_real,eq,AwgnFieldToolkit.mul_zero]
  have vv : 0<dot v v := by
    rw [vb,dot_scale_left_real,dot_scale_right_real]
    exact mul_pos b0 (mul_pos b0 ep)
  have xL' j : RealConverges (fun t=>w t*coordinates (F t) (α t) j) (-(c*q j)) := by
    rw [←hant];exact xL j
  obtain ⟨J,θ,r,rp,rl,tm,cmp,zr,lim⟩ :=
    antipodal_two_column_balance_full_rate F G α w z δ ap am wp zp v q c vv qp vq cp dL DL xL' room
  refine ⟨c,cp,J,θ,r,rp,rl,tm,cmp,?_⟩
  intro Y
  have E t : Y t=(fun j=>coordinates (F (t+J)) (θ t) j+r t*G (t+J) j) := by
    dsimp only [Y,F,G]
    rw [orthogonal_residual_add_vectors,weighted_projection_residual_commute,fixed_frame_residual_scale]
  constructor
  · intro t
    have hz := zr t
    change dot v (fun j=>coordinates (F (t+J)) (θ t) j+r t*G (t+J) j)=0 ∧
      dot q (fun j=>coordinates (F (t+J)) (θ t) j+r t*G (t+J) j)=0 at hz
    rw [← E t,vb,dot_scale_left_real] at hz
    have H := div_mul_cancel (a:=1) (show b≠0 by grind only)
    have P := congrArg (fun x:R=>x*(1/b)) hz.1
    exact ⟨by grind only,hz.2⟩
  · intro j
    simpa only [E] using lim j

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
