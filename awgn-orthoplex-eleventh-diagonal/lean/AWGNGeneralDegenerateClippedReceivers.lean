import AWGNDegenerateClippedReceivers
import AWGNGeneralDegenerateNegativeReceivers

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)

set_option maxHeartbeats 850000 in
theorem general_physical_degenerate_clipped_receivers {d f : Nat}
    (x y : Nat→Fin (3+f)→Fin d→R) (T LA : Nat→R) (K c : R)
    (ht : ∀ t,0<T t) (hT : DivergesPositively T) (hk : 0≤K) (hc : 0≤c)
    (hLA : ∀ t,0≤LA t)
    (hu : ∀ t i,dot (x t i) (x t i)=1 ∧ dot (y t i) (y t i)=1)
    (cap : ∀ t i j,i≠j→
      (T t*T t)*dot (x t i) (x t j)≤K ∧ (T t*T t)*dot (x t i) (y t j)≤K ∧
      (T t*T t)*dot (y t i) (x t j)≤K ∧ (T t*T t)*dot (y t i) (y t j)≤K)
    (α : Nat→Fin 2→R) (hα : ∀ t i,0≤α t i) (mα : ∀ t,finSum (α t)=1)
    (hi : ∀ t,CoordinateIndependent (physicalAxis (x t) (y t)))
    (vr : Fin f→R) (vR : Fin f→Fin d→R) (w ρ : Nat→R) (v : Fin d→R)
    (hw : RealConverges w 0) (hw0 : ∀ t,0<w t) (hv : 0<dot v v) :
    let X := fun t=>scaledCenter (x t) (y t) (T t)
    let V := fun t=>physicalAxis (x t) (y t)
    let N := fun t=>siteProfile (X t)
    let C := K+1
    let s := fun t=>(1:R)/T t
    let A := fun t=>coordinates (fun i=>X t (general_degenerateFirst i)) (α t)
    let B := fun t=>X t general_degenerateThird
    let n := fun t=>N t general_degenerateThird
    let P := fun t=>2*C*finSum (fun i=>α t i*N t (general_degenerateFirst i))
    let ap := fun t=>orthogonalResidual (V t) (hi t) (A t)
    let bp := fun t=>orthogonalResidual (V t) (hi t) (B t)
    (∀ t i,N t (general_degenerateFirst i)≤LA t*α t i)→
    (∀ t,C*s t*s t*finSum (fun i=>N t i*N t i)≤1/2)→
    (∀ i,RealConverges (fun t=>s t*N t i) 0)→
    RealConverges (fun t=>P t*s t*s t*LA t) 0→
    (∀ r,RealConverges (fun t=>N t (general_degenerateFinite r)) (vr r))→
    (∀ r j,RealConverges (fun t=>orthogonalResidual (V t) (hi t) (X t (general_degenerateFinite r)) j) (vR r j))→
    (∀ j,RealConverges (fun t=>w t*bp t j) (v j))→
    (∀ t j,ap t j=ρ t*bp t j)→
    (∀ t,realAbs (ρ t)*(2*C*n t)≤c*P t)→
    ∀ r,RealConverges (fun t=>dot (vectorMix (A t) (B t) (clippedRayLeft (ρ t)) (clippedRayRight (ρ t)))
      (X t (general_degenerateFinite r))) 0 := by
  intro X V N C s A B n P ap bp bal small shr aL nR limR wB line scale
  let F := fun t j=>w t*bp t j
  let θ := fun t=>clippedRayLeft (ρ t)
  let γ := fun t=>clippedRayRight (ρ t)
  let U := fun t=>dot (A t) (B t)
  let H := fun t=>dot (bp t) (bp t)
  let W := fun t=>dot (ap t) (bp t)
  let SF := fun t=>finSum (fun i : Fin f=>N t (general_degenerateFinite i)*N t (general_degenerateFinite i))
  let a := fun t=>P t*s t*s t*LA t
  let b := fun t=>C*(s t*n t)*(s t*n t)
  let bFinite := fun t=>P t*(C*n t)*s t*s t*SF t
  let ma := fun t=>a t+2*(1+a t)*b t
  let mb := fun t=>2*b t*bFinite t+bFinite t
  let L := 2*(K+1)
  have c0 : 0≤C := by dsimp [C];grind
  have hL : K+1≤L := by dsimp [L];grind
  have sp t : 0≤s t := AwgnFieldToolkit.le_of_lt (inverse_positive_of_positive _ (ht t))
  have n0 t i : 0≤N t i := by have M:=site_profile_ge_one (X t) i;grind
  have n1 t : 0≤n t := n0 t general_degenerateThird
  have SFL : RealConverges SF (finSum (fun i=>vr i*vr i)) :=
    limit_finSum _ _ (fun i=>limit_mul _ _ _ _ (nR i) (nR i))
  have PL := weighted_scaled_profiles_vanish N s α general_degenerateFirst sp n0 hα mα shr
  have bL : RealConverges b 0 := by
    have J := limit_mul _ _ _ _ (limit_mul _ _ _ _ (limit_const C) (shr general_degenerateThird)) (shr general_degenerateThird)
    simpa only [AwgnFieldToolkit.mul_zero] using J
  have fL : RealConverges bFinite 0 := by
    have J := limit_mul _ _ _ _ (limit_const (2*C*C)) (limit_mul _ _ _ _
      (limit_mul _ _ _ _ PL (shr general_degenerateThird)) SFL)
    have E : (fun t=>2*C*C*((s t*finSum (fun i=>α t i*N t (general_degenerateFirst i))*(s t*n t))*SF t))=bFinite := by
      funext t;dsimp [bFinite,P];grind
    rwa [E,show 2*C*C*((0*0)*finSum (fun i=>vr i*vr i))=0 by grind] at J
  have maL : RealConverges ma 0 := by
    have J := limit_add _ _ _ _ aL (limit_mul _ _ _ _
      (limit_mul _ _ _ _ (limit_const (2:R)) (limit_add _ _ _ _ (limit_const (1:R)) aL)) bL)
    simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.zero_add] using J
  have mbL : RealConverges mb 0 := by
    have J := limit_add _ _ _ _ (limit_mul _ _ _ _ (limit_mul _ _ _ _ (limit_const (2:R)) bL) fL) fL
    simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.zero_add] using J
  obtain ⟨J0,JH⟩ := maL (1/2) (by grind)
  obtain ⟨J1,JG⟩ := mbL 1 (by grind)
  let J := J0+J1
  let i := fun t=>t+J
  have sh (u : Nat→R) (a : R) (h : RealConverges u a) : RealConverges (fun t=>u (i t)) a :=
    convergence_after_common_tail _ _ h J
  have H0 t : 0≤H t := AwgnFieldProjection.dot_self_nonneg _
  have Hcap t : H t≤n t*n t := by
    have Q := orthogonal_residual_squared_le_source (V t) (hi t) (B t)
    have Rb := (realAbs_bounds (dot (B t) (B t))).2.2
    have S := site_profile_dot (X t) general_degenerateThird general_degenerateThird
    change H t≤dot (B t) (B t) at Q
    change realAbs (dot (B t) (B t))≤n t*n t at S
    exact AwgnFieldToolkit.le_trans Q (AwgnFieldToolkit.le_trans Rb S)
  have cross t := general_degenerate_singleton_common_budget (x t) (y t) (T t) K (s t) (LA t)
    (ht t) hk rfl (hLA t) (hu t) (cap t) (α t) (hα t) (mα t) (hi t) (bal t) (small t)
  have mb0 t : 0≤mb t := by
    have Q := AwgnFieldToolkit.mul_nonneg
      (AwgnFieldToolkit.mul_nonneg (show 0≤(2:R) by grind) (cross t).1.2.1) (cross t).1.2.2.1
    have F := (cross t).1.2.2.1
    change 0≤bFinite t at F
    dsimp [mb,b,bFinite] at Q ⊢
    dsimp [bFinite] at F
    grind
  have Wform t : W t=ρ t*H t := by
    have eq : ap t=(fun j=>ρ t*bp t j) := funext (line t)
    dsimp [W]
    rw [eq,dot_scale_left_real]
  have bounds t : θ (i t)*(K-U (i t))≤L+γ (i t)*(2*(n (i t)*n (i t))) ∧
      0≤(θ (i t)*ρ (i t)+γ (i t))*H (i t) ∧
      (θ (i t)*ρ (i t)+γ (i t))*H (i t)≤K+1 := by
    have Aa := (JH (i t) (by dsimp [i,J];omega)).1
    have Bb := (JG (i t) (by dsimp [i,J];omega)).1
    have E := (cross (i t)).2.1.2
    change realAbs (U (i t)-W (i t))≤ma (i t)*(K-U (i t))+mb (i t) at E
    rw [Wform] at E
    have G := clipped_ray_cross_budget K (U (i t)) (ρ (i t)) (H (i t)) (ma (i t)) (mb (i t))
      (by have Q:=mb0 (i t);grind) (cross (i t)).2.1.1 (H0 (i t)) (by grind) E
    change θ (i t)*(K-U (i t))≤2*(K+mb (i t))+2*γ (i t)*H (i t) ∧
      0≤(θ (i t)*ρ (i t)+γ (i t))*H (i t) ∧
      (θ (i t)*ρ (i t)+γ (i t))*H (i t)≤K+mb (i t) at G
    have B := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (Hcap (i t))
      (AwgnFieldToolkit.mul_nonneg (show 0≤(2:R) by grind) (clipped_ray_weights (ρ (i t))).2.2.1)
    dsimp [L]
    exact ⟨by grind,G.2.1,by grind⟩
  let ar := fun t=>orthogonalResidual (V t) (hi t) (vectorMix (A t) (B t) (θ t) (γ t))
  have arLine t : ar t=(fun j=>(θ t*ρ t+γ t)*bp t j) := by
    unfold ar
    rw [orthogonal_residual_vector_mix]
    funext j
    change θ t*ap t j+γ t*bp t j=(θ t*ρ t+γ t)*bp t j
    rw [line t j]
    grind
  have arAbs t : realAbs (dot (ar (i t)) (bp (i t)))≤K+1 := by
    have Q := bounds t
    rw [arLine,dot_scale_left_real]
    change realAbs ((θ (i t)*ρ (i t)+γ (i t))*H (i t))≤K+1
    unfold realAbs
    simp only [Q.2.1,ite_true]
    exact Q.2.2
  have divg := normalized_ray_dot_diverges bp F v w wB hv hw hw0 (fun _ _=>rfl)
  have line' t : ∃ c:R,ar t=(fun j=>c*F t j) :=
    line_in_normalized_ray ar bp F w hw0 (fun _ _=>rfl) (fun t=>⟨_,arLine t⟩) t
  have divg' : DivergesPositively (fun t=>dot (F (i t)) (bp (i t))) :=
    divergence_after_common_tail _ divg J
  have zero : ∀ j,RealConverges (fun t=>ar (i t) j) 0 :=
    normal_line_tends_zero_of_cross_bound (fun t=>ar (i t)) (fun t=>F (i t)) (fun t=>bp (i t))
      (fun _=>1) v (K+1) (fun t=>line' (i t)) (fun j=>sh _ _ (wB j))
      (by simpa only [Lean.Grind.Semiring.one_mul] using divg')
      ⟨0,fun t _=>by simpa only [Lean.Grind.Semiring.one_mul] using arAbs t⟩
  have low := general_physical_degenerate_negative_receivers
    (fun t=>x (i t)) (fun t=>y (i t)) (fun t=>T (i t)) (fun t=>LA (i t)) K c L
    (fun t=>ht (i t)) (divergence_after_common_tail _ hT J) hk hc hL (fun t=>hLA (i t))
    (fun t=>hu (i t)) (fun t=>cap (i t)) (fun t=>α (i t)) (fun t=>hα (i t)) (fun t=>mα (i t))
    (fun t=>θ (i t)) (fun t=>γ (i t)) (fun t=>AwgnFieldToolkit.le_of_lt (clipped_ray_weights (ρ (i t))).1)
    (fun t=>(clipped_ray_weights (ρ (i t))).2.2.1) (fun t=>(clipped_ray_weights (ρ (i t))).2.2.2.1)
    (fun t=>hi (i t)) vr vR (fun t=>bal (i t)) (fun t=>small (i t))
    (fun j=>sh _ _ (shr j)) (sh _ _ aL) (fun r=>sh _ _ (nR r))
    (fun t=>clipped_ray_scale (ρ (i t)) (2*C*n (i t)) (P (i t)) c
      (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (by grind) c0) (n1 (i t))) (scale (i t)))
    (fun t=>(bounds t).1) zero (fun r j=>sh _ _ (limR r j))
  intro r ε he
  obtain ⟨N,H⟩ := low r ε he
  refine ⟨N+J,fun t ht=>?_⟩
  have Q := H (t-J) (by omega)
  have jEq : i (t-J)=t := by dsimp [i];omega
  let u r := fun t=>dot (vectorMix (A t) (B t) (θ t) (γ t)) (X t (general_degenerateFinite r))
  change u r (i (t-J))-0<ε ∧ 0-u r (i (t-J))<ε at Q
  rwa [jEq] at Q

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
