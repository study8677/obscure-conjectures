import AWGNCoupledNormalizedDeficitRecovery
import AWGNResidualReceiverProjectionIrrelevant

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg)

set_option maxHeartbeats 3500000 in
theorem scaled_boundary_finite_receiver_limit {n d : Nat}
    (W : Nat→Fin n→Fin d→R) (hw : ∀ t,CoordinateIndependent (W t))
    (U F : Nat→Fin d→R) (κ e h : Nat→R) (K L : R) (x f : Fin d→R)
    (κ0 : ∀ t,0≤κ t) (κL : RealConverges κ L)
    (e0 : ∀ t,0≤e t) (h0 : ∀ t,0≤h t) (eL : RealConverges e 0) (hL : RealConverges h 0)
    (cap : ∀ t,dot (U t) (F t)≤K)
    (pL : ∀ j,RealConverges (fun t=>κ t*orthogonalResidual (W t) (hw t) (U t) j) (x j))
    (fL : ∀ j,RealConverges (fun t=>F t j) (f j))
    (err : ∀ t,realAbs (κ t*(dot (U t) (F t)-dot (orthogonalResidual (W t) (hw t) (U t))
      (orthogonalResidual (W t) (hw t) (F t))))≤e t*(κ t*(K-dot (U t) (F t)))+h t) :
    RealConverges (fun t=>κ t*dot (U t) (F t)) (dot x f) ∧
    dot x f≤L*K ∧
    (0<L→RealConverges (fun t=>dot (U t) (F t)) ((dot x f)/L)) := by
  let u := fun t=>dot (U t) (F t)
  let p := fun t=>dot (orthogonalResidual (W t) (hw t) (U t)) (orthogonalResidual (W t) (hw t) (F t))
  let D := fun t (_ : Fin 1)=>κ t*(K-u t)
  let Y := fun t (_ : Fin 1)=>κ t*(K-p t)
  have PL : RealConverges (fun t=>κ t*p t) (dot x f) := by
    have H := limit_dot _ _ _ _ pL fL
    have E t : dot (fun j=>κ t*orthogonalResidual (W t) (hw t) (U t) j) (F t)=κ t*p t := by
      rw [dot_scale_left_real]
      dsimp only [p]
      rw [dot_residual_with_raw_or_projected]
    simpa only [E] using H
  have KL := limit_mul _ _ _ _ κL (limit_const K)
  have DY : ∀ i : Fin 1,RealConverges (fun t=>Y t i) (L*K-dot x f) := by
    have H := limit_sub _ _ _ _ KL PL
    have J t : κ t*K-κ t*p t=κ t*(K-p t) := by grind only
    simpa only [J,Y] using fun _=>H
  have non t i : 0≤D t i := mul_nonneg (κ0 t) (by have P:=cap t;dsimp [u];grind only)
  have one t : finSum (D t)=κ t*(K-u t) := by
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
    change κ t*(K-u t)+0=_
    grind only
  have charge t i : realAbs (D t i-Y t i)≤e t*finSum (D t)+h t := by
    rw [one]
    have E : D t i-Y t i= -(κ t*(u t-p t)) := by dsimp [D,Y];grind only
    have negAbs (x : R) : realAbs (-x)=realAbs x := by unfold realAbs;split <;> split <;> grind only
    rw [E,negAbs]
    exact err t
  have ⟨DL,_⟩ := coupled_normalized_deficit_recovery D Y (fun _=>L*K-dot x f) e h non e0 h0 eL hL DY charge
  have finL : RealConverges (fun t=>κ t*u t) (dot x f) := by
    have H := limit_sub _ _ _ _ KL (DL 0)
    have E t : κ t*K-D t 0=κ t*u t := by dsimp [D];grind only
    have E' : L*K-(L*K-dot x f)=dot x f := by grind only
    simpa only [E,E'] using H
  have Z : 0≤L*K-dot x f := by
    by_cases H : 0≤L*K-dot x f
    · exact H
    · let eps : R := -(L*K-dot x f)/2
      have ep : 0<eps := by
        dsimp [eps]
        exact (dual_positive_quantities_nonzero _ _ (show 0< -(L*K-dot x f) by grind only)
          (show (0:R)<2 by grind only)).2.2.2
      obtain ⟨J,HJ⟩ := DL 0 eps ep
      have E := (HJ J (by omega)).1
      have G := non J 0
      have I := AwgnFieldToolkit.div_mul_cancel (a:= -(L*K-dot x f)) (b:=2) (by grind only)
      dsimp [eps] at E
      grind only
  refine ⟨finL,by grind only,?_⟩
  intro Lp
  exact recovery_limit_when_weight_positive _ _ _ _ Lp κL finL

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
