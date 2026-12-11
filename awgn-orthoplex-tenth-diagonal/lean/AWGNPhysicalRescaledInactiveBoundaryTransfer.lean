import AWGNCoupledPhysicalOwnerScores
import AWGNCoupledPhysicalDeficitLimits
import AWGNPhysicalScaledInactiveUnitFromGaps
import AWGNFiniteReceiverAfterScaledInactiveSolve
import AWGNCoupledProjectionCharge
import AWGNCompanionFullProjectionTransfer

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans div_mul_cancel)

set_option maxHeartbeats 7900000 in
theorem physical_rescaled_inactive_boundary_transfer {n a k d : Nat}
    (W : Nat→Fin n→Fin d→R) (hw : ∀ t,CoordinateIndependent (W t))
    (Z : Nat→Fin a→Fin d→R) (Y : Nat→Fin k→Fin d→R)
    (A : Fin n→Option (Fin a)) (B : Fin n→Option (Fin k))
    (θ : Nat→Fin a→R) (b : Nat→Fin n→R) (z : Nat→Fin k→R)
    (s eps : Nat→R) (K C : R)
    (sp : ∀ t,0<s t) (sL : RealConverges s 0) (e0 : ∀ t,0≤eps t) (eL : RealConverges eps 0)
    (C0 : 0≤C) (bp : ∀ t i,0<b t i) (zp : ∀ t i,0<z t i)
    (bl : ∀ i,RealConverges (fun t=>s t/b t i) 0)
    (θ0 : ∀ t i,0≤θ t i) (θ1 : ∀ t,finSum (θ t)=1)
    (ow : ∀ t i j,B i=some j→b t i=z t j)
    (cap : ∀ t i j,dot (Z t i) (Y t j)≤K)
    (coarse : ∀ t i j,realAbs (axisDefect (W t) i j)≤C*(s t*s t)*(1/b t i)*(1/b t j))
    (axisB : ∀ t i p j,B i=some p→realAbs (dot (W t i) (Z t j))≤C*s t*(K-dot (Z t j) (Y t p)))
    (cross : ∀ t i j p q,B i=some p→B j=none→A j=some q→
      realAbs (axisDefect (W t) i j)≤C*(s t*s t)*(K-dot (Z t q) (Y t p)))
    (axisA : ∀ t i j p,B i=none→A i=some p→
      realAbs (dot (W t i) (Y t j))≤C*s t*(K-dot (Z t p) (Y t j)))
    (coarseY : ∀ t i j,realAbs (dot (W t i) (Y t j))≤C*s t*(1/b t i)*(1/z t j))
    (freeN : ∀ t i,B i=none→A i=none→1/b t i≤C)
    (freeY : ∀ t i j,B i=none→A i=none→realAbs (z t j*dot (W t i) (Y t j))≤C)
    (F : Nat→Fin d→R) (κ : Nat→R) (κ0 : ∀ t,0≤κ t) (Lκ : R)
    (κL : RealConverges κ Lκ)
    (xInf : Fin d→R) (bInf : Fin k→Fin d→R)
    (zL : ∀ i,RealConverges (fun t=>z t i) 0)
    (zs : ∀ i,RealConverges (fun t=>s t/z t i) 0)
    (recvCap : ∀ t i,dot (Z t i) (F t)≤K)
    (recvAxis : ∀ t i j,B i=none→A i=some j→
      realAbs (dot (W t i) (F t))≤C*s t*(K-dot (Z t j) (F t)))
    (D : R) (D0 : 0≤D) (bd : ∀ t i,realAbs (dot (W t i) (F t))≤D) :
    let U := fun t=>coordinates (Z t) (θ t)
    let P := fun t=>orthogonalResidual (W t) (hw t) (U t)
    let Yp := fun t i=>orthogonalResidual (W t) (hw t) (Y t i)
    let x := fun t=>projectionCoefficients (W t) (hw t) (U t)
    (∀ j,RealConverges (fun t=>κ t*P t j) (xInf j)) →
    (∀ i j,RealConverges (fun t=>z t i*Yp t i j) (bInf i j)) →
    (∀ t i j,B i=none→A i=some j→realAbs (x t i)≤eps t*(θ t j/s t)) →
    (∀ t i,B i=none→A i=none→realAbs (x t i)≤eps t) →
    ∃ J : Nat,
      (∀ i,RealConverges (fun t=>κ (t+J)*z (t+J) i*(K-dot (U (t+J)) (Y (t+J) i)))
        (-(dot xInf (bInf i)))) ∧
      (∀ i,dot xInf (bInf i)≤0) ∧
      ∃ e h : Nat→R,(∀ t,0≤e t) ∧ (∀ t,0≤h t) ∧ RealConverges e 0 ∧ RealConverges h 0 ∧
        ∀ t,realAbs (κ (t+J)*(dot (U (t+J)) (F (t+J))-
          dot (P (t+J)) (orthogonalResidual (W (t+J)) (hw (t+J)) (F (t+J)))))≤
          e t*(κ (t+J)*(K-dot (U (t+J)) (F (t+J))))+h t := by
  intro U P Yp x pL yL ownx freex
  obtain ⟨J,e,h,eh,hh,eLim,hLim,err⟩ :=
    coupled_physical_owner_normalized_deficit_charge W hw Z Y A B θ b z s eps K C sp sL e0 eL C0 bp zp
      bl θ0 θ1 ow cap coarse axisB cross axisA coarseY freeN freeY ownx freex
  let Sh := fun (f : Nat→R) (c : R) (h : RealConverges f c)=>convergence_after_common_tail f c h J
  have absN (a : R) : realAbs (-a)=realAbs a := by unfold realAbs;split <;> split <;> grind only
  have err' t i : realAbs (z (t+J) i*(dot (U (t+J)) (Y (t+J) i)-dot (P (t+J)) (Yp (t+J) i)))≤
      e t*finSum (fun i=>z (t+J) i*(K-dot (U (t+J)) (Y (t+J) i)))+h t := by
    have E : z (t+J) i*(K-dot (U (t+J)) (Y (t+J) i))-z (t+J) i*(K-dot (P (t+J)) (Yp (t+J) i))=
      -(z (t+J) i*(dot (U (t+J)) (Y (t+J) i)-dot (P (t+J)) (Yp (t+J) i))) := by grind only
    have H := err t i
    change realAbs (z (t+J) i*(K-dot (U (t+J)) (Y (t+J) i))-z (t+J) i*(K-dot (P (t+J)) (Yp (t+J) i)))≤_ at H
    rwa [E,absN] at H
  have ⟨gap,pol⟩ := coupled_physical_deficit_limits (fun t=>U (t+J)) (fun t=>P (t+J))
    (fun t=>Y (t+J)) (fun t=>Yp (t+J)) (fun t=>κ (t+J)) (fun t=>z (t+J)) K Lκ xInf bInf
    (fun t=>κ0 _) (fun t j=>le_of_lt (zp _ _)) (Sh _ _ κL) (fun i=>Sh _ _ (zL i))
    (fun j=>Sh _ _ (pL j)) (fun i j=>Sh _ _ (yL i j))
    (fun t j=>centroid_dot_cap _ _ _ K (θ1 (t+J)) (θ0 (t+J)) (fun i=>cap _ i j))
    e h eh hh eLim hLim err'
  have unit i : RealConverges (fun t=>κ (t+J)*(s (t+J)*(K-dot (U (t+J)) (Y (t+J) i)))) 0 := by
    have H := bounded_normalized_deficit_implies_unit_gap (fun t=>s (t+J)) (fun t=>z (t+J) i)
      (fun t=>κ (t+J)*(K-dot (U (t+J)) (Y (t+J) i))) (-(dot xInf (bInf i)))
      (fun t=>zp _ _) (Sh _ _ (zs i))
      (by simpa only [show ∀ a b c:R,a*(b*c)=b*a*c by intros;grind only] using gap i)
    simpa only [show ∀ a b c:R,a*(b*c)=b*(a*c) by intros;grind only] using H
  have late := physical_scaled_inactive_unit_coefficients_of_small_deficits
    (fun t=>W (t+J)) (fun t=>hw (t+J)) (fun t=>Z (t+J)) (fun t=>Y (t+J)) A B
    (fun t=>θ (t+J)) (fun t=>b (t+J)) (fun t=>s (t+J)) (fun t=>eps (t+J)) (fun t=>κ (t+J))
    K C Lκ (fun t=>sp _) (Sh _ _ sL) (fun t=>e0 _) (Sh _ _ eL)
    (fun t=>κ0 _) (Sh _ _ κL) C0 (fun t=>bp _) (fun i=>Sh _ _ (bl i))
    (fun t=>θ0 _) (fun t=>θ1 _) (fun t=>cap _) (fun t=>coarse _) (fun t=>axisB _)
    (fun t=>cross _) (fun t=>freeN _) unit (fun t=>ownx _) (fun t=>freex _)
  let dead := fun i=>(B i).isSome
  exact ⟨J,gap,pol,finite_receiver_after_scaled_inactive_unit_solve (fun t=>W (t+J)) (fun t=>hw (t+J))
    (fun t=>Z (t+J)) (fun t=>F (t+J)) A dead (fun t=>θ (t+J)) (fun t=>s (t+J))
    (fun t=>eps (t+J)) (fun t=>κ (t+J)) K C D Lκ (fun t=>sp _) (fun t=>e0 _)
    (Sh _ _ eL) C0 D0 (fun t=>κ0 _) (Sh _ _ κL) (fun t=>θ0 _) (fun t=>θ1 _) (fun t=>recvCap _)
    (fun t i j I Jx=>recvAxis (t+J) i j (by
      cases V:B i with
      | none=>rfl
      | some u=>simp only [dead,V,Option.isSome_some,Bool.true_eq_false] at I) Jx)
    (fun t=>bd _) (fun t i j I J=>ownx _ i j (by
      cases V:B i with
      | none=>rfl
      | some u=>simp only [dead,V,Option.isSome_some,Bool.true_eq_false] at I) J)
    (fun t i I J=>freex _ i (by
      cases V:B i with
      | none=>rfl
      | some u=>simp only [dead,V,Option.isSome_some,Bool.true_eq_false] at I) J) late⟩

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
