import AWGNDegenerateTailGeometry
import AWGNPhysicalCanonicalReindex
import AWGNGeneralDegenerateClippedReceivers
import AWGNGeneralThreeSpanningClosed

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates basisVec finSum CoordinateIndependent dot_comm)
open PlanarAux (score perp)
theorem general_three_clipped_weights_coordinates {d f : Nat} (X : Fin (3+f)→Fin d→R)
    (α : Fin 2→R) (θ γ : R) :
    coordinates (fun i=>X (generalThreeAnchor i)) (threeClippedWeights α θ γ)=
      vectorMix (coordinates (fun i=>X (general_degenerateFirst i)) α) (X general_degenerateThird) θ γ := by
  funext j
  unfold coordinates threeClippedWeights vectorMix
  rw [AwgnFieldProjection.finSum_partition (m:=2) (k:=1)]
  simp only [Fin.addCases_left,Fin.addCases_right]
  have A (i : Fin 2) : generalThreeAnchor (f:=f) (Fin.castAdd 1 i)=general_degenerateFirst i := by
    apply Fin.ext;rfl
  have B (i : Fin 1) : generalThreeAnchor (f:=f) (Fin.natAdd 2 i)=general_degenerateThird := by
    have H : i=0 := by omega
    subst i
    apply Fin.ext; rfl
  rw [AwgnFieldProjection.finSum_succ (n:=0),AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
  simp only [A,B]
  rw [←AwgnFieldProjection.finSum_scale]
  congr
  funext i
  grind

set_option maxHeartbeats 1400000 in
theorem general_physical_degenerate_three_opposite_labels {f : Nat}
    (x y : Nat→Fin (3+f)→Fin ((3+f)+2)→R) (T : Nat→R) (K B : R)
    (w : Nat→Fin (3+f)→R) (ω : Fin (3+f)→R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hw : ∀ t i,0<w t i ∧ w t i≤B)
    (hwL : ∀ i,RealConverges (fun t=>w t i) (ω i))
    (hhA : ∀ i : Fin 2,ω (general_degenerateFirst i)=0)
    (hhB : ω general_degenerateThird=0)
    (hfin : ∀ t r,w t (general_degenerateFinite r)=1)
    (hu : ∀ t i,dot (x t i) (x t i)=1 ∧ dot (y t i) (y t i)=1)
    (cap : ∀ t i j,i≠j→
      (T t*T t)*dot (x t i) (x t j)≤K ∧ (T t*T t)*dot (x t i) (y t j)≤K ∧
      (T t*T t)*dot (y t i) (x t j)≤K ∧ (T t*T t)*dot (y t i) (y t j)≤K)
    (v : Fin (3+f)→Fin ((3+f)+2)→R)
    (hraw : ∀ i k,RealConverges (fun t=>pairCenter (x t i) (y t i) k) 0)
    (hv : ∀ i k,RealConverges (fun t=>w t i*scaledCenter (x t) (y t) (T t) i k) (v i k))
    (ha : ∀ j k,RealConverges (fun t=>physicalAxis (x t) (y t) j k) (basisVec (Fin.castAdd 2 j) k))
    (hind : ∀ t,CoordinateIndependent (physicalAxis (x t) (y t)))
    (hhead : ∀ t,TrivialKernel (normalHead (physicalAxis (x t) (y t))))
    (hnzA : ∀ i : Fin 2,∃ j,v (general_degenerateFirst i) j≠0)
    (hnzB : ∃ j,v general_degenerateThird j≠0)
    (hopA : PlanarAux.OppositePlanarRays (arbitraryOppositePoint (v (general_degenerateFirst 0))) (arbitraryOppositePoint (v (general_degenerateFirst 1))))
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((f+1:Nat):R)*((f+1:Nat):R)-((f+1:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) := by
  let X := fun t=>scaledCenter (x t) (y t) (T t)
  let V := fun t=>physicalAxis (x t) (y t)
  let N := fun t=>siteProfile (X t)
  let s := fun t=>(1:R)/T t
  let C : R := K+1
  let Y := fun t i=>orthogonalResidual (V t) (hind t) (X t i)
  let Z := fun t=>C*s t*s t*finSum (fun i=>N t i*N t i)
  have canon i : ∀ j,dot (v i) (basisVec (Fin.castAdd 2 j))=0 :=
    mixed_scale_rescaled_pair_normal x y T K w B hT ht hk
      (fun t i=>⟨AwgnFieldToolkit.le_of_lt (hw t i).1,(hw t i).2⟩)
      hu cap v (fun j=>basisVec (Fin.castAdd 2 j)) hraw hv ha i
  have proj := mixed_scale_projection_convergence V X w v hind ha hv canon
  have hshr := scaled_site_profile_near_zero x y T ht hT hraw
  have hZ : RealConverges Z 0 := by
    have P := limit_finSum (fun t i=>(s t*N t i)*(s t*N t i)) (fun _=>(0:R)*0)
       (fun i=>limit_mul _ _ _ _ (hshr i) (hshr i))
    have Q := limit_mul _ _ _ _ (limit_const C) P
    simp only [AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.mul_zero] at Q
    have E : (fun t=>C*finSum (fun i=>(s t*N t i)*(s t*N t i)))=Z := by
      funext t
      have F : (fun i=>(s t*N t i)*(s t*N t i))=(fun i=>(s t*s t)*(N t i*N t i)) := by
        funext i
        grind
      rw [F,AwgnFieldProjection.finSum_scale]
      dsimp [Z]
      grind
    rwa [E] at Q
  obtain ⟨J₀,H₀⟩ := hZ (1/2) (by grind)
  have zsmall t (H : J₀≤t) : Z t≤1/2 := by
    have P := (H₀ t H).1
    grind
  have n0 t i : 0≤N t i := by have H := site_profile_ge_one (X t) i;grind
  classical
  let ia := general_degenerateFirst (f:=f)
  let ib := general_degenerateThird (f:=f)
  let ir := general_degenerateFinite (f:=f)
  let A₀ := arbitraryOppositePoint (v (general_degenerateFirst 0))
  let A₁ := arbitraryOppositePoint (v (general_degenerateFirst 1))
  let B₀ := arbitraryOppositePoint (v ib)
  let F := fun t j=>w t ib*Y t ib j
  let Pv := fun t i j=>w t (ia i)*Y t (ia i) j
  have headv i j : v i (Fin.castAdd 2 j)=0 := by
    have E := canon i j
    rwa [basis_dot] at E
  have pos i (hi : ∃ j,v i j≠0) : 0<dot (v i) (v i) := by
    have H := AwgnFieldProjection.dot_self_nonneg (v i)
    by_cases E : dot (v i) (v i)=0
    · obtain ⟨j,hj⟩ := hi
      exact False.elim (hj (AwgnFieldProjection.dot_self_eq_zero _ E j))
    · grind
  have pA : 0<score A₀ A₀ := by
    change 0<score (arbitraryOppositePoint (v (general_degenerateFirst 0))) (arbitraryOppositePoint (v (general_degenerateFirst 0)))
    rw [←arbitrary_opposite_point_score (headv (ia 0))]
    exact pos _ (hnzA 0)
  have vBpos : 0<dot (v ib) (v ib) := pos _ hnzB
  have pB : 0<score B₀ B₀ := by
    change 0<score (arbitraryOppositePoint (v ib)) (arbitraryOppositePoint (v ib))
    rwa [←arbitrary_opposite_point_score (headv ib)]
  have cp t i j (ne : i≠j) : dot (X t i) (X t j)≤K := by
    obtain ⟨A,B,C,D⟩ := cap t i j ne
    have E := (physical_pair_sharp_box (x t) (y t) (T t) K A B C D).1
    change 0≤K-dot (X t i) (X t j) at E
    grind
  have cross (i j : Fin (3+f)) (ne : i≠j) (z : ω i=0) :
      score (arbitraryOppositePoint (v i)) (arbitraryOppositePoint (v j))≤0 := by
    rw [←arbitrary_opposite_point_score (headv i)]
    have P := limit_mul _ _ _ _ (hwL i) (hwL j)
    rw [z,AwgnFieldToolkit.zero_mul] at P
    exact mixed_scale_cross_limit_nonpositive X w v K
      (fun t i=>AwgnFieldToolkit.le_of_lt (hw t i).1) cp hv ne P
  have anchor_neq (i : Fin 2) : ia i≠ib := by
    intro E
    have H := congrArg Fin.val E
    change i.val=2 at H
    omega
  have polarB : score A₀ B₀=0 := planar_opposite_finite_polar _ _ _ hopA
    (cross (ia 0) ib (anchor_neq 0) (hhA 0)) (cross (ia 1) ib (anchor_neq 1) (hhA 1))
  have ori := planar_nonzero_perp_of_orthogonal A₀ B₀ pA pB polarB
  let sgn := orientationSign (perp A₀ B₀)
  let h := fun t i=>sgn*perp (tailPoint (Y t (ia i))) (tailPoint (F t))
  have sign := perp_opp_angles A₀ A₁ B₀ hopA ori
  let a₀ := sgn*perp A₀ B₀
  let a₁ := sgn*perp A₁ B₀
  have dlim (i : Fin 2) : RealConverges (fun t=>w t (ia i)*h t i)
      (sgn*perp (arbitraryOppositePoint (v (ia i))) B₀) := by
    have G := PlanarAux.limit_planar_perp (fun t=>tailPoint (Pv t i)) (fun t=>tailPoint (F t))
      (arbitraryOppositePoint (v (ia i))) B₀
      (proj (ia i) (Fin.natAdd (3+f) (0:Fin 2))) (proj (ia i) (Fin.natAdd (3+f) (1:Fin 2)))
      (proj ib (Fin.natAdd (3+f) (0:Fin 2))) (proj ib (Fin.natAdd (3+f) (1:Fin 2)))
    have J := limit_mul _ _ _ _ (limit_const sgn) G
    have eq : (fun t=>sgn*perp (tailPoint (Pv t i)) (tailPoint (F t)))=
        (fun t=>w t (ia i)*h t i) := by
      funext t
      dsimp [Pv,h,tailPoint,normalTail,perp]
      grind
    rwa [eq] at J
  have nW i (hω : ω i=0) : RealConverges (fun t=>w t i*N t i) (coordSize (v i)) := by
    have P := weighted_site_profile_limit X (fun t=>w t i) (ω i) (v i) i
      (fun t=>AwgnFieldToolkit.le_of_lt (hw t i).1) (hwL i) (hv i)
    rw [hω,AwgnFieldToolkit.zero_add] at P
    exact P
  have sp t : 0≤s t := AwgnFieldToolkit.le_of_lt (inverse_positive_of_positive _ (ht t))
  have c0 : 0<C := by dsimp [C];grind
  obtain ⟨JA,α,LA,hα,mα,hLA,bal,cancel,aL⟩ := opposite_convex_weights_common_tail h
    (fun t i=>w t (ia i)) (fun t i=>N t (ia i)) s C (fun t i=>n0 t _) sp
    (AwgnFieldToolkit.le_of_lt c0) a₀ a₁ sign.1 sign.2 (dlim 0) (dlim 1)
    (fun i=>coordSize (v (ia i))) (fun i=>nW _ (hhA i))
    (fun i=>site_l1_positive_of_nonzero _ (hnzA i)) (fun i=>hshr (ia i))
  have Fpos : RealConverges (fun t=>dot (F t) (F t)) (dot (v ib) (v ib)) :=
    limit_dot _ _ _ _ (proj ib) (proj ib)
  let q := dot (v ib) (v ib)/2
  have qpos : 0<q := by dsimp [q];grind
  obtain ⟨JQ,HQ⟩ := Fpos q qpos
  have Fbound t (h : JQ≤t) : q≤dot (F t) (F t) := by
    have E := (HQ t h).2
    dsimp [q] at E ⊢
    grind
  obtain ⟨S,S0,JS,HS⟩ := eventual_bound _ _ (nW _ hhB)
  have tDot i : RealConverges (fun t=>w t (ia i)*dot (Y t (ia i)) (F t)) (dot (v (ia i)) (v ib)) := by
    have G := limit_dot _ _ _ _ (proj (ia i)) (proj ib)
    have Eq : (fun t=>dot (Pv t i) (F t))=(fun t=>w t (ia i)*dot (Y t (ia i)) (F t)) := by
      funext t
      exact dot_scale_left_real _ _ _
    rwa [Eq] at G
  obtain ⟨M,M0,JM,HM⟩ := weighted_scalar_tail_profile_bound (fun t i=>w t (ia i)) (fun t i=>N t (ia i))
    (fun t i=>dot (Y t (ia i)) (F t)) (fun i=>coordSize (v (ia i))) (fun i=>dot (v (ia i)) (v ib))
    (fun t i=>(hw t (ia i)).1) (fun i=>nW _ (hhA i)) (fun i=>site_l1_positive_of_nonzero _ (hnzA i)) tDot
  let J := J₀+JQ+JS+JM
  let tA := fun t=>t+J
  let τ := fun t=>tA t+JA
  let β := fun t=>α (tA t)
  let Ac := fun t=>coordinates (fun i=>X (τ t) (ia i)) (β t)
  let PAc := fun t=>orthogonalResidual (V (τ t)) (hind (τ t)) (Ac t)
  have sh (u : Nat→R) (v : R) (h : RealConverges u v) : RealConverges (fun t=>u (τ t)) v :=
    convergence_after_common_tail _ _ (convergence_after_common_tail _ _ h JA) J
  have Forth t j : dot (V t j) (F t)=0 := by
    dsimp [F]
    rw [dot_scale_right_real,orthogonal_residual_spec]
    grind
  have fnz t : ∃ k : Fin 2,normalTail (m:=3+f) (g:=2) (F (τ t)) k≠0 := by
    by_cases H : ∃ k : Fin 2,normalTail (m:=3+f) (g:=2) (F (τ t)) k≠0
    · exact H
    · exfalso
      have E : normalTail (m:=3+f) (g:=2) (F (τ t))=normalTail (m:=3+f) (g:=2) (fun _=>0) := by
        funext k
        change normalTail (m:=3+f) (g:=2) (F (τ t)) k=0
        by_cases z : normalTail (m:=3+f) (g:=2) (F (τ t)) k=0
        · exact z
        · exact False.elim (H ⟨k,z⟩)
      have G := normal_graph_same_tail (V (τ t)) (hhead (τ t)) (F (τ t)) (fun _=>0)
        (Forth (τ t)) (fun j=>by unfold dot; simp [AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]) E
      have P := Fbound (τ t) (by dsimp [τ,tA,J];omega)
      rw [G] at P
      have E₀ : dot (fun _ : Fin ((3+f)+2)=>(0:R)) (fun _=>0)=0 := by unfold dot;simp [AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]
      rw [E₀] at P
      grind
  have Pr t : PAc t=coordinates (fun i=>Y (τ t) (ia i)) (β t) :=
    weighted_projection_residual_commute _ _ _ _
  have tailzero t : perp (tailPoint (PAc t)) (tailPoint (F (τ t)))=0 := by
    have Q := tail_point_perp_weights (fun i=>Y (τ t) (ia i)) (β t) (tailPoint (F (τ t))) sgn
    have Z := cancel (tA t)
    change finSum (fun i=>β t i*(sgn*perp (tailPoint (Y (τ t) (ia i))) (tailPoint (F (τ t)))))=0 at Z
    rw [←Pr t,Z] at Q
    have nz := orientation_sign_square (perp A₀ B₀)
    change sgn*sgn=1 at nz
    grind
  have LineF t := normal_line_of_zero_tail_perp (V (τ t)) (hhead (τ t)) (PAc t) (F (τ t))
    (orthogonal_residual_spec _ _ _) (Forth (τ t)) (fnz t) (tailzero t)
  let ρ := fun t=>Classical.choose (LineF t)*w (τ t) ib
  have line t j : PAc t j=ρ t*Y (τ t) ib j := by
    have P := Classical.choose_spec (LineF t) j
    change PAc t j=Classical.choose (LineF t)*(w (τ t) ib*Y (τ t) ib j) at P
    dsimp [ρ]
    grind
  let c := (S*M)/q
  have cq : c*q=S*M := AwgnFieldToolkit.div_mul_cancel (by grind)
  have cgood : 0≤c := by
    have Q := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg
      (AwgnFieldToolkit.le_of_lt S0) M0) (AwgnFieldToolkit.le_of_lt (inverse_positive_of_positive _ qpos))
    dsimp [c]
    grind
  have ratio t : realAbs (ρ t)*(2*C*N (τ t) ib)≤
      c*(2*C*finSum (fun i=>β t i*N (τ t) (ia i))) := by
    let U := finSum (fun i=>β t i*N (τ t) (ia i))
    have bnd := weighted_normal_scalar_profile_bound (fun i=>Y (τ t) (ia i)) (F (τ t))
      (β t) (fun i=>N (τ t) (ia i)) M (hα (tA t))
      (fun i=>HM (τ t) (by dsimp [τ,tA,J];omega) i)
    rw [←Pr t] at bnd
    have RR := normalized_line_ratio_deficit_bound (PAc t) (Y (τ t) ib) (F (τ t))
      (ρ t) (w (τ t) ib) (N (τ t) ib) q S (M*U) (hw (τ t) ib).1 (n0 _ _) qpos
      (fun _=>rfl) (line t) (Fbound (τ t) (by dsimp [τ,tA,J];omega))
      ((HS (τ t) (by dsimp [τ,tA,J];omega)).2) bnd
    have Q : realAbs (ρ t)*N (τ t) ib≤c*U := by
      by_cases A : realAbs (ρ t)*N (τ t) ib≤c*U
      · exact A
      · have E := AwgnFieldToolkit.mul_pos qpos (show 0<realAbs (ρ t)*N (τ t) ib-c*U by grind)
        have Seq : q*(c*U)=(S*M)*U := by
          have E : q*(c*U)=(c*q)*U := by grind
          rw [E,cq]
        grind
    have G := AwgnFieldToolkit.mul_le_mul_of_nonneg_right Q
      (AwgnFieldToolkit.mul_nonneg (show 0≤(2:R) by grind) (AwgnFieldToolkit.le_of_lt c0))
    dsimp [U] at G
    grind
  have LZ r k : RealConverges (fun t=>Y t (ir r) k) (v (ir r) k) := by
    have L := proj (ir r) k
    have Eq : (fun t=>w t (ir r)*Y t (ir r) k)=(fun t=>Y t (ir r) k) := by
      funext t
      rw [hfin t r]
      grind
    rwa [Eq] at L
  have LX r k : RealConverges (fun t=>X t (ir r) k) (v (ir r) k) := by
    have L := hv (ir r) k
    have Eq : (fun t=>w t (ir r)*X t (ir r) k)=(fun t=>X t (ir r) k) := by
      funext t
      rw [hfin t r]
      grind
    rwa [Eq] at L
  have nZ r : RealConverges (fun t=>N t (ir r)) (1+coordSize (v (ir r))) :=
    limit_add _ _ _ _ (limit_const 1) (coord_size_general_limit _ _ (LX r))
  have aSmall : RealConverges (fun t=>(2*C*finSum (fun i=>β t i*N (τ t) (ia i)))*
      s (τ t)*s (τ t)*LA (tA t)) 0 := by
    exact convergence_after_common_tail _ _ aL J
  have lows := general_physical_degenerate_clipped_receivers
    (fun t=>x (τ t)) (fun t=>y (τ t)) (fun t=>T (τ t)) (fun t=>LA (tA t)) K c
    (fun t=>ht (τ t)) (divergence_after_common_tail _ (divergence_after_common_tail _ hT JA) J)
    hk cgood (fun t=>hLA (tA t)) (fun t=>hu (τ t)) (fun t=>cap (τ t)) β
    (fun t=>hα (tA t)) (fun t=>mα (tA t)) (fun t=>hind (τ t))
    (fun r=>1+coordSize (v (ir r))) (fun r=>v (ir r)) (fun t=>w (τ t) ib) ρ (v ib)
    (by have H:=sh _ _ (hwL ib);rwa [hhB] at H) (fun t=>(hw (τ t) ib).1) vBpos
    (fun t i=>bal (tA t) i) (fun t=>zsmall (τ t) (by dsimp [τ,tA,J];omega)) (fun i=>sh _ _ (hshr i))
    aSmall (fun r=>sh _ _ (nZ r)) (fun r j=>sh _ _ (LZ r j))
    (fun j=>sh _ _ (proj ib j)) line ratio
  let μ := fun t=>threeClippedWeights (β t) (clippedRayLeft (ρ t)) (clippedRayRight (ρ t))
  have Wm t := three_clipped_weights_mass (β t) (clippedRayLeft (ρ t)) (clippedRayRight (ρ t))
      (hα (tA t)) (AwgnFieldToolkit.le_of_lt (clipped_ray_weights (ρ t)).1)
      (clipped_ray_weights (ρ t)).2.2.1 (mα (tA t)) (clipped_ray_weights (ρ t)).2.2.2.1
  have ne0 i : ia 0≠ir i := by
    intro E
    have Q := congrArg Fin.val E
    change 0=3+i.val at Q
    omega
  have ne1 i : ia 1≠ir i := by
    intro E
    have Q := congrArg Fin.val E
    change 1=3+i.val at Q
    omega
  have neb i : ib≠ir i := by
    intro E
    have Q := congrArg Fin.val E
    change 2=3+i.val at Q
    omega
  have finite_same_polar r : score A₀ (arbitraryOppositePoint (v (ir r)))=0 :=
    planar_opposite_finite_polar _ _ _ hopA (cross (ia 0) _ (ne0 r) (hhA 0)) (cross (ia 1) _ (ne1 r) (hhA 1))
  have finite_pair_pos r s : 0≤dot (v (ir r)) (v (ir s)) := by
    rw [arbitrary_opposite_point_score (headv (ir r))]
    exact score_finite_pair_nonnegative_of_common_polar A₀ B₀ _ _ pA pB
      (finite_same_polar r) (finite_same_polar s) polarB
      (cross ib _ (neb r) hhB) (cross ib _ (neb s) hhB)
  have Eμ t : coordinates (fun i=>X (τ t) (generalThreeAnchor i)) (μ t)=
      vectorMix (Ac t) (X (τ t) ib) (clippedRayLeft (ρ t)) (clippedRayRight (ρ t)) :=
    general_three_clipped_weights_coordinates _ _ _ _
  have cL r : RealConverges (fun t=>dot (coordinates (fun i=>X (τ t) (generalThreeAnchor i)) (μ t))
      (X (τ t) (generalThreeResidual r))) 0 := by
    have Q := lows r
    change RealConverges (fun t=>dot (vectorMix (Ac t) (X (τ t) ib) (clippedRayLeft (ρ t)) (clippedRayRight (ρ t)))
      (X (τ t) (ir r))) 0 at Q
    have EQ : (fun t=>dot (coordinates (fun i=>X (τ t) (generalThreeAnchor i)) (μ t)) (X (τ t) (generalThreeResidual r)))=
      (fun t=>dot (vectorMix (Ac t) (X (τ t) ib) (clippedRayLeft (ρ t)) (clippedRayRight (ρ t))) (X (τ t) (ir r))) := by
      funext t
      rw [Eμ]
      rfl
    rwa [EQ]
  have Rl r s := limit_dot _ _ _ _ (fun j=>sh _ _ (LX r j)) (fun j=>sh _ _ (LX s j))
  have low := general_three_weighted_residual_edges_nonnegative_lower
    (fun t=>x (τ t)) (fun t=>y (τ t)) (fun t=>T (τ t)) μ (fun t=>(Wm t).1) (fun t=>(Wm t).2)
    _ finite_pair_pos φ hφ0 hφ1 cL Rl
  intro ε he
  obtain ⟨N,H⟩ := low ε he
  refine ⟨N+J+JA,fun t ht=>?_⟩
  have B₁ := H (t-(J+JA)) (by omega)
  have Eq : τ (t-(J+JA))=t := by dsimp [τ,tA];omega
  rwa [Eq] at B₁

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
