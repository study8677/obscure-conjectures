import AWGNDegenerateNegativeReceivers
import AWGNGeneralDegenerateNegativeBudget

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum finSum_nonneg finSum_scale CoordinateIndependent)

set_option maxHeartbeats 650000 in
theorem general_physical_degenerate_negative_receivers {d f : Nat}
    (x y : Nat→Fin (3+f)→Fin d→R) (T LA : Nat→R) (K c L : R)
    (ht : ∀ t,0<T t) (hT : DivergesPositively T) (hk : 0≤K) (hc : 0≤c)
    (hL : K+1≤L) (hLA : ∀ t,0≤LA t)
    (hu : ∀ t i,dot (x t i) (x t i)=1 ∧ dot (y t i) (y t i)=1)
    (cap : ∀ t i j,i≠j→
      (T t*T t)*dot (x t i) (x t j)≤K ∧ (T t*T t)*dot (x t i) (y t j)≤K ∧
      (T t*T t)*dot (y t i) (x t j)≤K ∧ (T t*T t)*dot (y t i) (y t j)≤K)
    (α : Nat→Fin 2→R) (hα : ∀ t i,0≤α t i) (mα : ∀ t,finSum (α t)=1)
    (θ γ : Nat→R) (hθ : ∀ t,0≤θ t) (hγ : ∀ t,0≤γ t) (mθ : ∀ t,θ t+γ t=1)
    (hi : ∀ t,CoordinateIndependent (physicalAxis (x t) (y t)))
    (vr : Fin f→R) (vR : Fin f→Fin d→R) :
    let X := fun t=>scaledCenter (x t) (y t) (T t)
    let V := fun t=>physicalAxis (x t) (y t)
    let N := fun t=>siteProfile (X t)
    let C := K+1
    let s := fun t=>(1:R)/T t
    let A := fun t=>coordinates (fun i=>X t (general_degenerateFirst i)) (α t)
    let B := fun t=>X t general_degenerateThird
    let n := fun t=>N t general_degenerateThird
    let P := fun t=>2*C*finSum (fun i=>α t i*N t (general_degenerateFirst i))
    (∀ t i,N t (general_degenerateFirst i)≤LA t*α t i)→
    (∀ t,C*s t*s t*finSum (fun i=>N t i*N t i)≤1/2)→
    (∀ i,RealConverges (fun t=>s t*N t i) 0)→
    RealConverges (fun t=>P t*s t*s t*LA t) 0→
    (∀ r,RealConverges (fun t=>N t (general_degenerateFinite r)) (vr r))→
    (∀ t,γ t*(2*C*n t)≤c*θ t*P t)→
    (∀ t,θ t*(K-dot (A t) (B t))≤L+γ t*(2*(n t*n t)))→
    (∀ j,RealConverges (fun t=>orthogonalResidual (V t) (hi t) (vectorMix (A t) (B t) (θ t) (γ t)) j) 0)→
    (∀ r j,RealConverges (fun t=>orthogonalResidual (V t) (hi t) (X t (general_degenerateFinite r)) j) (vR r j))→
    ∀ r,RealConverges (fun t=>dot (vectorMix (A t) (B t) (θ t) (γ t)) (X t (general_degenerateFinite r))) 0 := by
  intro X V N C s A B n P bal small shr al nR scale defAB zero limR r
  let Nr := fun t=>N t (general_degenerateFinite r)
  let SF := fun t=>finSum (fun i : Fin f=>N t (general_degenerateFinite i)*N t (general_degenerateFinite i))
  let U := fun t=>dot (vectorMix (A t) (B t) (θ t) (γ t)) (X t (general_degenerateFinite r))
  let D := fun t=>K-dot (B t) (X t (general_degenerateFinite r))
  let τ := fun t=>2*(s t+P t*s t*s t*s t*LA t)
  let H := fun t=>2*(n t*n t)
  let J := fun t=>2*(C*P t*s t*s t*s t*SF t)*n t
  let a := fun t=>((1+c)*P t*s t*s t*LA t)+(τ t*H t+L*H t*s t)*s t
  let b := fun t=>(τ t*L+θ t*J t)*s t*D t+((1+c)*θ t*P t)*(C*Nr t)*s t*s t*SF t
  have sp t : 0≤s t := AwgnFieldToolkit.le_of_lt (inverse_positive_of_positive _ (ht t))
  have C0 : 0≤C := by dsimp [C];grind
  have L0 : 0≤L := by have M:C≤L:=hL;grind
  have n0 t i : 0≤N t i := by have F:=site_profile_ge_one (X t) i;grind
  have θbox t : 0≤θ t ∧ θ t≤1 := ⟨hθ t,by have A:=mθ t;have B:=hγ t;grind⟩
  have D0 t : 0≤D t := by
    obtain ⟨a,b,c,d⟩ := cap t general_degenerateThird (general_degenerateFinite r) (by
      intro E;have H:=congrArg Fin.val E;change 2=3+r.val at H;omega)
    exact (physical_pair_sharp_box (x t) (y t) (T t) K a b c d).1
  have P0 t : 0≤P t :=
    AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (by grind) C0)
     (finSum_nonneg _ (fun i=>AwgnFieldToolkit.mul_nonneg (hα t i) (n0 t _)))
  have SF0 t : 0≤SF t :=
    finSum_nonneg _ (fun i=>AwgnFieldToolkit.mul_nonneg (n0 t _) (n0 t (general_degenerateFinite i)))
  have sL : RealConverges s 0 := reciprocal_diverges_to_zero T ht hT
  have vL := weighted_scaled_profiles_vanish N s α general_degenerateFirst sp n0 hα mα shr
  have PL : RealConverges (fun t=>P t*s t) 0 := by
    have G := limit_mul _ _ _ _ (limit_const (2*C)) vL
    have Eq : (fun t=>2*C*(s t*finSum (fun i=>α t i*N t (general_degenerateFirst i))))=(fun t=>P t*s t) := by
      funext t
      dsimp [P];grind
    rwa [Eq,AwgnFieldToolkit.mul_zero] at G
  have SFL : RealConverges SF (finSum (fun i=>vr i*vr i)) :=
    limit_finSum _ _ (fun i=>limit_mul _ _ _ _ (nR i) (nR i))
  have DL : RealConverges (fun t=>s t*D t) 0 := by
    have M := limit_mul _ _ _ _ sL (limit_const K)
    have J := limit_mul _ _ _ _ (shr general_degenerateThird) (nR r)
    have L := limit_add _ _ _ _ M J
    rw [AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add] at L
    refine nonnegative_squeeze_zero _ _ L (fun t=>AwgnFieldToolkit.mul_nonneg (sp t) (D0 t)) (fun t=>?_ )
    have Cap := site_profile_dot (X t) general_degenerateThird (general_degenerateFinite r)
    have box := realAbs_bounds (dot (B t) (X t (general_degenerateFinite r)))
    change realAbs (dot (B t) (X t (general_degenerateFinite r)))≤n t*Nr t at Cap
    have G := AwgnFieldToolkit.mul_le_mul_of_nonneg_left
      (show D t≤K+n t*Nr t by dsimp [D];grind) (sp t)
    grind
  have aL : RealConverges a 0 :=
    degenerate_negative_multiplier_vanishes P s LA n c L al (shr general_degenerateThird)
  have bL : RealConverges b 0 :=
    degenerate_negative_additive_from_scaled_deficit P s LA n SF Nr D θ C c L _ (vr r)
      θbox sL PL al (shr general_degenerateThird) SFL (nR r) DL
  have τ0 t : 0≤τ t := by
    have G := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg
      (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (P0 t) (sp t)) (sp t)) (sp t)) (hLA t)
    dsimp [τ]
    have P := sp t
    grind
  have H0 t : 0≤H t := by
    have J := AwgnFieldToolkit.mul_nonneg (n0 t general_degenerateThird) (n0 t general_degenerateThird)
    dsimp [H,n]
    grind
  have a0 t : 0≤a t := by
    have A := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg
      (AwgnFieldToolkit.mul_nonneg (show 0≤1+c by grind) (P0 t)) (sp t)) (sp t)) (hLA t)
    have B := AwgnFieldToolkit.mul_nonneg (τ0 t) (H0 t)
    have F := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg L0 (H0 t)) (sp t)
    have J := AwgnFieldToolkit.mul_nonneg (show 0≤τ t*H t+L*H t*s t by grind) (sp t)
    dsimp [a]
    grind
  have b0 t : 0≤b t := by
    have J0 : 0≤J t := by
      have H := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (show 0≤(2:R) by grind)
        (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg
          (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg C0 (P0 t)) (sp t)) (sp t)) (sp t)) (SF0 t))) (n0 t general_degenerateThird)
      exact H
    have A := AwgnFieldToolkit.mul_nonneg (τ0 t) L0
    have B := AwgnFieldToolkit.mul_nonneg (hθ t) J0
    have F := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg
      (show 0≤τ t*L+θ t*J t by grind) (sp t)) (D0 t)
    have G := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg
      (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg
        (show 0≤1+c by grind) (hθ t)) (P0 t)) (AwgnFieldToolkit.mul_nonneg C0 (n0 t (general_degenerateFinite r)))) (sp t)) (sp t)) (SF0 t)
    dsimp [b,Nr]
    grind
  have bd t := general_physical_negative_mixed_finite_receiver_budget (x t) (y t) (T t) K (s t) (LA t)
    (ht t) hk rfl (hLA t) (hu t) (cap t) (α t) (hα t) (mα t) (hi t)
    (θ t) (γ t) c L (hθ t) (hγ t) (mθ t) hc hL r (bal t) (small t) (scale t) (defAB t)
  let W := fun t=>dot (orthogonalResidual (V t) (hi t) (vectorMix (A t) (B t) (θ t) (γ t)))
    (orthogonalResidual (V t) (hi t) (X t (general_degenerateFinite r)))
  have err t : realAbs (U t-W t)≤a t*(K-U t)+b t := by
    have G := (bd t).2
    change realAbs (U t-W t)≤_ at G
    dsimp [a,b]
    grind
  have W0 : RealConverges W 0 := by
    have P := limit_dot _ _ _ _ zero (limR r)
    have E : dot (fun _ : Fin d=>0) (vR r)=0 := by
      unfold dot
      simp [AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero]
    rwa [E] at P
  refine finite_receiver_actual_vanishes U W a b (fun _=>1) K 1 aL bL (limit_const 1)
    a0 b0 (fun _=>by grind) (fun t=>(bd t).1) W0 (fun t=>?_)
  simpa only [Lean.Grind.Semiring.one_mul] using err t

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
