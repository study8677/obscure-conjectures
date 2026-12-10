import AWGNGeneralDegenerateCanonical

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates basisVec finSum CoordinateIndependent dot_comm)
open PlanarAux (score perp)

set_option maxHeartbeats 1600000 in
theorem owned_degenerate_three_canonical_geometry {n f : Nat}
    (V : Nat→Fin n→Fin (n+2)→R) (hind : ∀ t,CoordinateIndependent (V t))
    (hhead : ∀ t,TrivialKernel (normalHead (V t)))
    (X : Nat→Fin (3+f)→Fin (n+2)→R)
    (w N : Nat→Fin (3+f)→R) (mass : Fin (3+f)→R)
    (s : Nat→R) (C : R)
    (n0 : ∀ t i,0≤N t i) (sp : ∀ t,0≤s t) (c0 : 0≤C)
    (hw : ∀ t i,0<w t i) (hshr : ∀ i,RealConverges (fun t=>s t*N t i) 0)
    (nW : ∀ i,RealConverges (fun t=>w t i*N t i) (mass i))
    (mpA : ∀ i : Fin 2,0<mass (general_degenerateFirst (f:=f) i))
    (hf : ∀ t i,w t (general_degenerateFinite (f:=f) i)=1)
    (v : Fin (3+f)→Fin (n+2)→R)
    (headv : ∀ i (j : Fin n),v i (Fin.castAdd 2 j)=0)
    (proj : ∀ i j,RealConverges (fun t=>w t i*orthogonalResidual (V t) (hind t) (X t i) j) (v i j))
    (hv : ∀ i j,RealConverges (fun t=>w t i*X t i j) (v i j))
    (hnzA : ∀ i : Fin 2,∃ j,v (general_degenerateFirst i) j≠0)
    (hnzB : ∃ j,v general_degenerateThird j≠0)
    (hopA : PlanarAux.OppositePlanarRays (arbitraryOppositePoint (v (general_degenerateFirst 0))) (arbitraryOppositePoint (v (general_degenerateFirst 1))))
    (cross : ∀ (i j : Fin (3+f)),i≠j→
      (i=general_degenerateFirst 0 ∨ i=general_degenerateFirst 1 ∨ i=general_degenerateThird) →
      score (arbitraryOppositePoint (v i)) (arbitraryOppositePoint (v j))≤0) :
    ∃ J JA : Nat,∃ (α : Nat→Fin 2→R) (LA ρ : Nat→R) (c : R),
      let τ := fun t : Nat=>(t+J)+JA
      let ia := general_degenerateFirst (f:=f)
      let ib := general_degenerateThird (f:=f)
      let ir := general_degenerateFinite (f:=f)
      let Y := fun t i=>orthogonalResidual (V t) (hind t) (X t i)
      let U := fun t=>coordinates (fun i=>X (τ t) (ia i)) (α t)
      (∀ t i,0≤α t i) ∧ (∀ t,finSum (α t)=1) ∧ (∀ t,0≤LA t) ∧
      (∀ t i,N (τ t) (ia i)≤LA t*α t i) ∧
      RealConverges (fun t=>(2*C*finSum (fun i=>α t i*N (τ t) (ia i)))*s (τ t)*s (τ t)*LA t) 0 ∧
      (∀ t j,orthogonalResidual (V (τ t)) (hind (τ t)) (U t) j=ρ t*Y (τ t) ib j) ∧
      0≤c ∧ (∀ t,realAbs (ρ t)*(2*C*N (τ t) ib)≤c*(2*C*finSum (fun i=>α t i*N (τ t) (ia i)))) ∧
      (∀ r j,RealConverges (fun t=>Y (τ t) (ir r) j) (v (ir r) j)) ∧
      (∀ r j,RealConverges (fun t=>X (τ t) (ir r) j) (v (ir r) j)) ∧
      (∀ r l,0≤dot (v (ir r)) (v (ir l))) := by
  classical
  let Y := fun t i=>orthogonalResidual (V t) (hind t) (X t i)
  let ia := general_degenerateFirst (f:=f)
  let ib := general_degenerateThird (f:=f)
  let ir := general_degenerateFinite (f:=f)
  let A₀ := arbitraryOppositePoint (v (general_degenerateFirst 0))
  let A₁ := arbitraryOppositePoint (v (general_degenerateFirst 1))
  let B₀ := arbitraryOppositePoint (v ib)
  let F := fun t j=>w t ib*Y t ib j
  let Pv := fun t i j=>w t (ia i)*Y t (ia i) j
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
  have anchor_neq (i : Fin 2) : ia i≠ib := by
    intro E
    have H := congrArg Fin.val E
    change i.val=2 at H
    omega
  have polarB : score A₀ B₀=0 := planar_opposite_finite_polar _ _ _ hopA
    (cross (ia 0) ib (anchor_neq 0) (Or.inl rfl)) (cross (ia 1) ib (anchor_neq 1) (Or.inr (Or.inl rfl)))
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
      (proj (ia i) (Fin.natAdd n (0:Fin 2))) (proj (ia i) (Fin.natAdd n (1:Fin 2)))
      (proj ib (Fin.natAdd n (0:Fin 2))) (proj ib (Fin.natAdd n (1:Fin 2)))
    have J := limit_mul _ _ _ _ (limit_const sgn) G
    have eq : (fun t=>sgn*perp (tailPoint (Pv t i)) (tailPoint (F t)))=
        (fun t=>w t (ia i)*h t i) := by
      funext t
      dsimp [Pv,h,tailPoint,normalTail,perp]
      grind
    rwa [eq] at J
  obtain ⟨JA,α,LA,hα,mα,hLA,bal,cancel,aL⟩ := opposite_convex_weights_common_tail h
    (fun t i=>w t (ia i)) (fun t i=>N t (ia i)) s C (fun t i=>n0 t _) sp
    c0 a₀ a₁ sign.1 sign.2 (dlim 0) (dlim 1)
    (fun i=>mass (ia i)) (fun i=>nW _)
    mpA (fun i=>hshr (ia i))
  have Fpos : RealConverges (fun t=>dot (F t) (F t)) (dot (v ib) (v ib)) :=
    limit_dot _ _ _ _ (proj ib) (proj ib)
  let q := dot (v ib) (v ib)/2
  have qpos : 0<q := by dsimp [q];grind
  obtain ⟨JQ,HQ⟩ := Fpos q qpos
  have Fbound t (h : JQ≤t) : q≤dot (F t) (F t) := by
    have E := (HQ t h).2
    dsimp [q] at E ⊢
    grind
  obtain ⟨S,S0,JS,HS⟩ := eventual_bound _ _ (nW ib)
  have tDot i : RealConverges (fun t=>w t (ia i)*dot (Y t (ia i)) (F t)) (dot (v (ia i)) (v ib)) := by
    have G := limit_dot _ _ _ _ (proj (ia i)) (proj ib)
    have Eq : (fun t=>dot (Pv t i) (F t))=(fun t=>w t (ia i)*dot (Y t (ia i)) (F t)) := by
      funext t
      exact dot_scale_left_real _ _ _
    rwa [Eq] at G
  obtain ⟨M,M0,JM,HM⟩ := weighted_scalar_tail_profile_bound (fun t i=>w t (ia i)) (fun t i=>N t (ia i))
    (fun t i=>dot (Y t (ia i)) (F t)) (fun i=>mass (ia i)) (fun i=>dot (v (ia i)) (v ib))
    (fun t i=>hw t (ia i)) (fun i=>nW _) mpA tDot
  let J := JQ+JS+JM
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
  have fnz t : ∃ k : Fin 2,normalTail (m:=n) (g:=2) (F (τ t)) k≠0 := by
    by_cases H : ∃ k : Fin 2,normalTail (m:=n) (g:=2) (F (τ t)) k≠0
    · exact H
    · exfalso
      have E : normalTail (m:=n) (g:=2) (F (τ t))=normalTail (m:=n) (g:=2) (fun _=>0) := by
        funext k
        change normalTail (m:=n) (g:=2) (F (τ t)) k=0
        by_cases z : normalTail (m:=n) (g:=2) (F (τ t)) k=0
        · exact z
        · exact False.elim (H ⟨k,z⟩)
      have G := normal_graph_same_tail (V (τ t)) (hhead (τ t)) (F (τ t)) (fun _=>0)
        (Forth (τ t)) (fun j=>by unfold dot; simp [AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]) E
      have P := Fbound (τ t) (by dsimp [τ,tA,J];omega)
      rw [G] at P
      have E₀ : dot (fun _ : Fin (n+2)=>(0:R)) (fun _=>0)=0 := by unfold dot;simp [AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]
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
      (ρ t) (w (τ t) ib) (N (τ t) ib) q S (M*U) (hw (τ t) ib) (n0 _ _) qpos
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
      (AwgnFieldToolkit.mul_nonneg (show 0≤(2:R) by grind) c0)
    dsimp [U] at G
    grind
  have LZ r k : RealConverges (fun t=>Y t (ir r) k) (v (ir r) k) := by
    have L := proj (ir r) k
    have Eq : (fun t=>w t (ir r)*Y t (ir r) k)=(fun t=>Y t (ir r) k) := by
      funext t
      rw [hf t r]
      grind
    rwa [Eq] at L
  have LX r k : RealConverges (fun t=>X t (ir r) k) (v (ir r) k) := by
    have L := hv (ir r) k
    have Eq : (fun t=>w t (ir r)*X t (ir r) k)=(fun t=>X t (ir r) k) := by
      funext t
      rw [hf t r]
      grind
    rwa [Eq] at L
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
    planar_opposite_finite_polar _ _ _ hopA (cross (ia 0) _ (ne0 r) (Or.inl rfl)) (cross (ia 1) _ (ne1 r) (Or.inr (Or.inl rfl)))
  have finite_pair_pos r s : 0≤dot (v (ir r)) (v (ir s)) := by
    rw [arbitrary_opposite_point_score (headv (ir r))]
    exact score_finite_pair_nonnegative_of_common_polar A₀ B₀ _ _ pA pB
      (finite_same_polar r) (finite_same_polar s) polarB
      (cross ib _ (neb r) (Or.inr (Or.inr rfl))) (cross ib _ (neb s) (Or.inr (Or.inr rfl)))
  exact ⟨J,JA,β,(fun t=>LA (tA t)),ρ,c,(fun t=>hα (tA t)),(fun t=>mα (tA t)),(fun t=>hLA (tA t)),
    (fun t=>bal (tA t)),convergence_after_common_tail _ _ aL J,line,cgood,ratio,
    (fun r j=>sh _ _ (LZ r j)),(fun r j=>sh _ _ (LX r j)),finite_pair_pos⟩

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
