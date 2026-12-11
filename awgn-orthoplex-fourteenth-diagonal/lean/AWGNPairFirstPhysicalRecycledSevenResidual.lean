import AWGNPairSingletonFirstMergeSevenResidual
import AWGNRecycledCalibrationRoom
import AWGNAntipodalFamilyMergedTargetEdgesUniversalResidual
import AWGNPairCoveringRebaseUniversalResidual
import AWGNPhysicalPairFullDensityRoom
import AWGNFourteenthExteriorAntipodalPairSingletonMergeSevenResidual

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 14500000 in
theorem divergent_pair_with_regular_singleton_recycled_first_sevenResidual {m n : Nat}
    (W : Nat→Fin n→Fin (n+7)→R) (W0 : Fin n→Fin (n+7)→R)
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (Z : Nat→CentroidBlock m→Fin (n+7)→R) (o : Fin n→CentroidBlock m) (good : CentroidBlock m→Prop)
    (s : Nat→R) (K H Q S G : R) (K0 : 0≤K)
    (fr : PhysicalMixedFrameTail Z W o good s K H Q S G)
    (A : Fin 2→CentroidBlock m) (D : CentroidBlock m)
    (ag : ∀ i,good (A i)) (dg : good D) (ai : Function.Injective A) (da : ∀ i,D≠A i)
    (v : CentroidBlock m→Fin (n+7)→R) (ω : CentroidBlock m→R) (dz : ω D=0)
    (pa : PairCoveringCompactOnUniversalResidual W W0 Z o good A s K S v id)
    (cA : R) (cp : 0<cA) (opp : ∀ j,v (A 1) j= -(cA*v (A 0) j))
    (wa : pa.weight=0)
    (r : R) (rp : 0<r) (pv : ∀ j,pa.val j= -(r*v D j))
    (ep : 0<dot (v (A 0)) (v (A 0))) (qp : 0<dot (v D) (v D)) (eq : dot (v (A 0)) (v D)=0) :
    let inv := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
    (∀ E,good E→RealConverges (fun t=>inv t E) (ω E)) →
    (∀ E,good E→∀ j,RealConverges (fun t=>inv t E*Z t E j) (v E j)) →
    ∃ J : Nat,∃ γ : Nat→Fin 3→R,∃ g : Nat→R, (∀ t,0<g t) ∧
      (∀ t i,0<γ t i) ∧ (∀ t,finSum (γ t)=1) ∧
      (∀ i j,RealConverges (fun t=>s (t+J)*s (t+J)*
        zeroSelfDeficit (fun l=>Z (t+J) (appendReservedOwner A D l)) K i j*γ t j/γ t i) 0) ∧
      (∀ t,dot (v (A 1)) (orthogonalResidual (W (t+J)) (fr.2.2.2.2.2.2.2.1 (t+J))
        (coordinates (fun i=>Z (t+J) (appendReservedOwner A D i)) (γ t)))=0) ∧
      (∀ t,dot (v D) (orthogonalResidual (W (t+J)) (fr.2.2.2.2.2.2.2.1 (t+J))
        (coordinates (fun i=>Z (t+J) (appendReservedOwner A D i)) (γ t)))=0) ∧
      (∀ j,RealConverges (fun t=>g t*orthogonalResidual (W (t+J)) (fr.2.2.2.2.2.2.2.1 (t+J))
        (coordinates (fun i=>Z (t+J) (appendReservedOwner A D i)) (γ t)) j) 0) ∧
      (∀ i,RealConverges (fun t=>s (t+J)/(g t*γ t i)) 0) ∧
      (RealConverges (fun t=>inv (t+J) (A 1)/(g t*γ t (Fin.castAdd 1 (1:Fin 2)))) 0) ∧
      (RealConverges (fun t=>inv (t+J) D/(g t*γ t (Fin.natAdd 2 (0:Fin 1)))) (1/r)) := by
  intro inv invL vL
  let U := fun t=>coordinates (fun i=>Z t (A i)) (pa.α t)
  let P := fun t=>orthogonalResidual (fun i=>W t (pa.p i)) (pa.h t) (U t)
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
  let hw := fr.2.2.2.2.2.2.2.1
  have wp t : 0<w t := compact_weight_positive _ _
  have A0 : ∃ j,pa.val j≠0 := by
    by_cases H : ∃ j,pa.val j≠0
    · exact H
    · have V : pa.val=(fun _=>0) := funext (fun j=>Classical.byContradiction (fun h=>H ⟨j,h⟩))
      have Z := pa.mass
      rw [wa,V] at Z
      simp [coordSize,realAbs,AwgnFieldProjection.finSum_zero] at Z
      grind only
  obtain ⟨PF,AF,zRoom,DF⟩ := physical_opposite_pair_full_density_room W W0 WL Z o good s K H Q S G fr A ag
    pa.p pa.h pa.α pa.ap pa.am w wp (fun i=>v (A i)) pa.val A0 pa.Wval cA cp opp ep pa.side pa.sideL
    (fun i=>vL _ (ag i)) pa.valL pa.sideOrth
  have SA := (physical_opposite_pair_full_normalizer W W0 WL Z o good s K H Q S G fr A ag
    pa.p pa.h pa.α pa.ap pa.am w wp (fun i=>v (A i)) pa.val A0 pa.Wval cA cp opp ep pa.side pa.sideL
    (fun i=>vL _ (ag i)) pa.valL pa.sideOrth).2.2.1
  have e1 : 0<dot (v (A 1)) (v (A 1)) := by
    have E : v (A 1)=(fun j=>(-cA)*v (A 0) j) := by funext j;rw [opp];grind only
    rw [E,dot_scale_left_real,dot_scale_right_real]
    have H := AwgnFieldToolkit.mul_pos (AwgnFieldToolkit.mul_pos cp cp) ep
    grind only
  have eQ : dot (v (A 1)) (v D)=0 := by
    have E : v (A 1)=(fun j=>(-cA)*v (A 0) j) := by funext j;rw [opp];grind only
    rw [E,dot_scale_left_real,eq,AwgnFieldToolkit.mul_zero]
  let F := fun t D=>orthogonalResidual (W t) (hw t) (Z t D)
  obtain ⟨J,θ,lam,mu,g,mix,gp,ratio,gA,gB,mass,cmp,bal,small⟩ :=
    antipodal_pair_singleton_recycled_balance (fun t i=>F t (A i)) (fun t=>F t D) pa.α
      (fun t i=>inv t (A i)) w (fun t=>inv t D) pa.ap pa.am wp (fun _=>compact_weight_positive _ _)
      (v (A 1)) (v D) pa.val r e1 qp eQ rp pv (AF 1) (DF D dg _ (vL D dg)) PF zRoom
  let c := r
  have pc : 0<c := rp
  let Aall := appendReservedOwner A D
  let wt : Nat→Fin 3→R := fun t=>appendReservedOwner (θ t) (mu t)
  let η := fun t=>t+J
  have es : StrictSteps η := fun t=>Nat.add_lt_add_right (Nat.lt_succ_self t) J
  let LL := fun (Y : Nat→R) (c : R) (h : RealConverges Y c)=>limit_along_strict_steps Y c h η es
  have rel := covering_pair_external_relative_universalResidual pa D dg da
  have deficit := nested_fine_macro_deficit_limit U (fun t=>Z t D) P (fun t=>Z t D) w (fun t=>inv t D)
    K pa.val (v D) (fun t=>le_of_lt (wp t)) (fun _=>le_of_lt (compact_weight_positive _ _))
    (by rw [←wa];exact pa.weightL) (by rw [←dz];exact invL _ dg) pa.valL (vL _ dg) rel
  have ds' : RealConverges (fun t=>s t/inv t D) 0 := by
    have E t : s t/inv t D=s t*centroidRawProfile (Z t D) := by
      have H := compact_weight_profile_mass (fun _ : Fin 1=>Z t D) 0
      change inv t D*centroidRawProfile (Z t D)=1 at H
      have p : 0<inv t D := compact_weight_positive _ _
      have C := AwgnFieldToolkit.div_mul_cancel (a:=s t) (show inv t D≠0 by grind only)
      have J := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show inv t D≠0 by grind only)
      grind only
    simpa only [E] using fr.1 _ dg
  let BB := fun t (_ : Fin 1)=>Z (η t) D
  let one : Nat→Fin 1→R := fun _ _=>1
  let nr := fun t=>centroidRawProfile (Z (η t) D)
  have nrp t : 0<nr t := by
    have H := site_profile_ge_one (fun _ : Fin 1=>Z (η t) D) 0
    change 1≤nr t at H
    grind only
  have cap := fr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have rL : RealConverges (fun t=>s t*centroidRawProfile (Z t D)) 0 := fr.1 _ dg
  have RR : RealConverges (fun t=>s (η t)*s (η t)*nr t*
          finSum (fun i=>one t i*centroidRawProfile (BB t i))) 0 := by
    have LL' := LL _ _ rL
    have H := limit_mul _ _ _ _ LL' LL'
    have Eq t : s (η t)*s (η t)*nr t*finSum (fun i=>one t i*centroidRawProfile (BB t i))=
        (s (η t)*centroidRawProfile (Z (η t) D))*(s (η t)*centroidRawProfile (Z (η t) D)) := by
      simp only [one,BB,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
        Lean.Grind.Semiring.one_mul,AwgnFieldToolkit.add_zero,nr]
      grind only
    simpa only [Eq,AwgnFieldToolkit.zero_mul] using H
  have κeq t : coordinates (BB t) (one t)=Z (η t) D := by
    funext j
    unfold coordinates
    simp only [BB,one,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
      Lean.Grind.Semiring.one_mul,AwgnFieldToolkit.add_zero]
  have rate := balanced_pair_merge_entry_rates (fun t i=>Z (η t) (A i)) BB (fun t=>pa.α (η t)) θ
    one (fun t _=>mu t) (fun t=>s (η t)) (fun t=>w (η t)) (fun t=>inv (η t) D) lam mu
    (fun t=>pa.major (η t)) nr K c (-(dot pa.val (v D))) K0 pc
    (fun t=>wp _) (fun _=>compact_weight_positive _ _) (fun t=>(mix t).1) (fun t=>(mix t).2.1)
    (fun t=>pa.ap _) (fun _ _=>by simp only [one];grind only) (fun t i=>(cmp t i).1) (fun t _=>(mix t).2.1)
    (fun t=>pa.am _) (fun t=>by simp only [one,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero])
    (fun t i=>(cmp t i).2) (fun t i=>by have M:=(mix t).2.1;simp only [one,Lean.Grind.Semiring.mul_one];grind only)
    (fun t=>pa.major0 _) (fun t=>le_of_lt (nrp t)) (fun t=>pa.majorN _)
    (fun t i=>by simp only [BB,one,nr,Lean.Grind.Semiring.mul_one];exact AwgnFieldToolkit.le_refl)
    (fun t i j ne=>cap _ _ _ (ag i) (ag j) (fun h=>ne (ai h))) (fun _ i j ne=>False.elim (ne (Subsingleton.elim i j)))
    (fun t i _=>cap _ _ _ (ag i) dg (Ne.symm (da i)))
    (LL _ _ pa.majorL) RR (fun i=>LL _ _ (SA i))
    (fun _=>by simpa only [one,Lean.Grind.Semiring.mul_one] using LL _ _ ds') ratio
    (by simpa only [κeq] using LL _ _ deficit)
  have Ueq t : coordinates (fun i=>Z (η t) (Aall i)) (wt t)=
      (fun j=>coordinates (fun i=>Z (η t) (A i)) (θ t) j+mu t*Z (η t) D j) := by
    funext j
    unfold coordinates
    rw [AwgnFieldProjection.finSum_partition (m:=2) (k:=1)]
    simp only [Aall,wt,append_reserved_owner_left,append_reserved_owner_right,
      AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  have roweq t : (fun i=>Z (η t) (Aall i))=Fin.addCases (motive:=fun _=>Fin (n+7)→R)
      (fun i=>Z (η t) (A i)) (BB t) := by
    funext i
    refine Fin.addCases (motive:=fun i=>Z (η t) (Aall i)=Fin.addCases (motive:=fun _=>Fin (n+7)→R)
      (fun i=>Z (η t) (A i)) (BB t) i) ?_ ?_ i
    · intro i;simp only [Aall,append_reserved_owner_left,Fin.addCases_left]
    · intro i;simp only [Aall,append_reserved_owner_right,Fin.addCases_right,BB]
  have Wp t i : 0<wt t i := Fin.addCases (m:=2) (n:=1) (motive:=fun i=>0<wt t i)
    (fun a=>by simpa only [wt,append_reserved_owner_left] using (cmp t a).1)
    (fun b=>by simpa only [wt,append_reserved_owner_right] using (mix t).2.1) i
  have Wm t : finSum (wt t)=1 := by
    rw [AwgnFieldProjection.finSum_partition (m:=2) (k:=1)]
    simp only [wt,append_reserved_owner_left,append_reserved_owner_right,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    -- Keep the two-atom sum folded rather than relying on simplification of individual entries.
    have J := mass t
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at J
    rw [J]
    exact (mix t).2.2
  have mergeNorm t : orthogonalResidual (W (η t)) (hw (η t))
      (coordinates (fun i=>Z (η t) (Aall i)) (wt t))=
      (fun j=>coordinates (fun i=>F (η t) (A i)) (θ t) j+mu t*F (η t) D j) := by
    rw [Ueq,orthogonal_residual_add_vectors,weighted_projection_residual_commute,fixed_frame_residual_scale]
  refine ⟨J,wt,g,gp,Wp,Wm,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j
    change RealConverges (fun t=>s (η t)*s (η t)*zeroSelfDeficit (fun a=>Z (η t) (Aall a)) K i j*wt t j/wt t i) 0
    simpa only [roweq,wt,appendReservedOwner] using rate i j
  · intro t
    change dot (v (A 1)) (orthogonalResidual (W (η t)) (hw (η t))
      (coordinates (fun i=>Z (η t) (Aall i)) (wt t)))=0
    rw [mergeNorm]
    exact (bal t).1
  · intro t
    change dot (v D) (orthogonalResidual (W (η t)) (hw (η t))
      (coordinates (fun i=>Z (η t) (Aall i)) (wt t)))=0
    rw [mergeNorm]
    exact (bal t).2
  · intro j
    change RealConverges (fun t=>g t*orthogonalResidual (W (η t)) (hw (η t))
      (coordinates (fun i=>Z (η t) (Aall i)) (wt t)) j) 0
    simpa only [mergeNorm] using small j
  · intro i
    refine Fin.addCases (m:=2) (n:=1) (motive:=fun i=>RealConverges (fun t=>s (η t)/(g t*wt t i)) 0) ?_ ?_ i
    · intro i
      have H := recycled_calibration_scaled_room (fun t=>s (η t)) g lam (fun t=>w (η t)) (fun t=>pa.α (η t) i)
        (fun t=>θ t i) 1 (fun t=>fr.2.1 _) gp (fun t=>(mix t).1) (fun t=>wp _)
        (fun t=>pa.ap _ _) (fun t=>(cmp t i).1) (fun t=>(cmp t i).2.1) (by grind only)
        gA (LL _ _ (SA i))
      simpa only [wt,append_reserved_owner_left] using H
    · intro i
      have H := recycled_calibration_singleton_room (fun t=>s (η t)) g mu (fun t=>inv (η t) D) r 0
        gp (fun t=>(mix t).2.1) (fun _=>compact_weight_positive _ _) rp gB (LL _ _ ds')
      simpa only [wt,append_reserved_owner_right,show (0:R)/r=0 by grind only] using H
  · have H := recycled_calibration_scaled_room (fun t=>inv (η t) (A 1)) g lam (fun t=>w (η t))
      (fun t=>pa.α (η t) 1) (fun t=>θ t 1) 1
      (fun _=>le_of_lt (compact_weight_positive _ _)) gp (fun t=>(mix t).1) (fun t=>wp _) (fun t=>pa.ap _ _)
      (fun t=>(cmp t 1).1) (fun t=>(cmp t 1).2.1) (by grind only) gA (LL _ _ (zRoom 1))
    simpa only [wt,append_reserved_owner_left] using H
  · have e : (fun t=>inv (η t) D/inv (η t) D)=(fun _=>1) := by
      funext t
      have H : 0<inv (η t) D := compact_weight_positive _ _
      grind only
    have H := recycled_calibration_singleton_room (fun t=>inv (η t) D) g mu (fun t=>inv (η t) D) r 1
      gp (fun t=>(mix t).2.1) (fun _=>compact_weight_positive _ _) rp gB (by rw [e];exact limit_const 1)
    simpa only [wt,append_reserved_owner_right] using H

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
