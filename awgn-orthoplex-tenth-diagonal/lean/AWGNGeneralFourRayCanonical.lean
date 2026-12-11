import AWGNGeneralFourRayBothSides
import AWGNGeneralFourRayFrame
import AWGNFourRaySignedOrientation
import AWGNRescaledProjectionLimits

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates basisVec finSum CoordinateIndependent dot_comm)
open PlanarAux (score perp)
set_option maxHeartbeats 1400000 in
theorem general_physical_four_ray_cross_from_limits {f : Nat}
    (x y : Nat→Fin (4+f)→Fin ((4+f)+2)→R) (T : Nat→R) (K B : R)
    (w : Nat→Fin (4+f)→R) (ω : Fin (4+f)→R)
    (hT : DivergesPositively T) (ht : ∀ t,0<T t) (hk : 0≤K)
    (hw : ∀ t i,0<w t i ∧ w t i≤B)
    (hwL : ∀ i,RealConverges (fun t=>w t i) (ω i))
    (hhA : ∀ i : Fin 2,ω (triA (b:=2) (f:=f) i)=0)
    (hhB : ∀ i : Fin 2,ω (triB (a:=2) (f:=f) i)=0)
    (hfin : ∀ t (r : Fin f),w t (triF (a:=2) (b:=2) r)=1)
    (hu : ∀ t i,dot (x t i) (x t i)=1 ∧ dot (y t i) (y t i)=1)
    (cap : ∀ t i j,i≠j→
      (T t*T t)*dot (x t i) (x t j)≤K ∧ (T t*T t)*dot (x t i) (y t j)≤K ∧
      (T t*T t)*dot (y t i) (x t j)≤K ∧ (T t*T t)*dot (y t i) (y t j)≤K)
    (v : Fin (4+f)→Fin ((4+f)+2)→R)
    (hraw : ∀ i k,RealConverges (fun t=>pairCenter (x t i) (y t i) k) 0)
    (hv : ∀ i k,RealConverges (fun t=>w t i*scaledCenter (x t) (y t) (T t) i k) (v i k))
    (ha : ∀ j k,RealConverges (fun t=>physicalAxis (x t) (y t) j k) (basisVec (Fin.castAdd 2 j) k))
    (hind : ∀ t,CoordinateIndependent (physicalAxis (x t) (y t)))
    (hhead : ∀ t,TrivialKernel (normalHead (physicalAxis (x t) (y t))))
    (hnzA : ∀ i : Fin 2,∃ j,v (triA (b:=2) (f:=f) i) j≠0)
    (hnzB : ∀ i : Fin 2,∃ j,v (triB (a:=2) (f:=f) i) j≠0)
    (hopA : PlanarAux.OppositePlanarRays (arbitraryOppositePoint (v (triA (b:=2) (f:=f) 0))) (arbitraryOppositePoint (v (triA (b:=2) (f:=f) 1))))
    (hopB : PlanarAux.OppositePlanarRays (arbitraryOppositePoint (v (triB (a:=2) (b:=2) (f:=f) 0))) (arbitraryOppositePoint (v (triB (a:=2) (b:=2) (f:=f) 1))))
    (ori : PlanarAux.perp (arbitraryOppositePoint (v (triA (b:=2) (f:=f) 0))) (arbitraryOppositePoint (v (triB (a:=2) (b:=2) (f:=f) 0)))≠0)
    (φ : R→R) (hφ0 : ∀ a,0≤φ a) (hφ1 : ∀ a,1+a≤φ a) :
    ∀ ε:R,0<ε→∃ N,∀ t,N≤t→
      4*(((f+2:Nat):R)*((f+2:Nat):R)-((f+2:Nat):R))-ε≤orderedTangentEnergy φ (T t*T t) (pairedSites (x t) (y t)) := by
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
  let ia := triA (a:=2) (b:=2) (f:=f)
  let ib := triB (a:=2) (b:=2) (f:=f)
  let ir := triF (a:=2) (b:=2) (f:=f)
  let A₀ := arbitraryOppositePoint (v (triA (b:=2) (f:=f) 0))
  let B₀ := arbitraryOppositePoint (v (triB (a:=2) (b:=2) (f:=f) 0))
  let ρ := orientationSign (perp A₀ B₀)
  let AT := signedPerpPoint ρ A₀
  let EX := fun t=>normalRotateE (normalGraphX (V t) (hhead t)) (normalGraphY (V t) (hhead t)) A₀.x A₀.y
  let FY := fun t j=>ρ*normalRotateF (normalGraphX (V t) (hhead t)) (normalGraphY (V t) (hhead t)) A₀.x A₀.y j
  let e := general_fixedTailVector (m:=4+f) A₀
  let fv := general_fixedTailVector (m:=4+f) AT
  have ⟨el,flraw⟩ := general_normal_rotate_canonical_limits V hhead ha A₀
  have fl j : RealConverges (fun t=>FY t j) (fv j) := by
    have H := limit_mul _ _ _ _ (limit_const ρ) (flraw j)
    change RealConverges (fun t=>FY t j) (ρ*general_fixedTailVector ⟨-A₀.y,A₀.x⟩ j) at H
    rwa [general_signed_perp_fixed_tail] at H
  have headv i j : v i (Fin.castAdd 2 j)=0 := by
    have E := canon i j
    rwa [basis_dot] at E
  have pA : 0<score A₀ A₀ := by
    change 0<score (arbitraryOppositePoint (v (triA (b:=2) (f:=f) 0))) (arbitraryOppositePoint (v (triA (b:=2) (f:=f) 0)))
    rw [←arbitrary_opposite_point_score (headv (triA (b:=2) (f:=f) 0))]
    have H := AwgnFieldProjection.dot_self_nonneg (v (triA (b:=2) (f:=f) 0))
    by_cases E : dot (v (triA (b:=2) (f:=f) 0)) (v (triA (b:=2) (f:=f) 0))=0
    · obtain ⟨j,hj⟩ := hnzA 0
      exact False.elim (hj (AwgnFieldProjection.dot_self_eq_zero _ E j))
    · grind
  have Nz : A₀.x≠0 ∨ A₀.y≠0 := by
    by_cases h : A₀.x=0
    · exact Or.inr (by intro G;unfold score at pA;rw [h,G] at pA;grind)
    · exact Or.inl h
  have pp : 0<score AT B₀ := by
    unfold AT
    rw [signed_perp_score]
    exact orientation_sign_positive (perp A₀ B₀) ori
  have aneg := planar_opposite_score_negative _ _ A₀ hopA pA
  have bneg := planar_opposite_score_negative _ _ AT hopB pp
  let hA := fun t i=>dot (EX t) (Y t (ia i))
  let hB := fun t i=>dot (FY t) (Y t (ib i))
  have dlim (G : Nat→Fin ((4+f)+2)→R) (g : PlanarAux.Point)
      (hl : ∀ k,RealConverges (fun t=>G t k) (general_fixedTailVector g k)) i :
      RealConverges (fun t=>w t i*dot (G t) (Y t i)) (score g (arbitraryOppositePoint (v i))) := by
    have P := limit_dot _ _ _ _ hl (proj i)
    have F₀ : dot (general_fixedTailVector g) (v i)=score g (arbitraryOppositePoint (v i)) := by
      calc
        dot (general_fixedTailVector g) (v i) =
            dot (general_fixedTailVector g) (general_fixedTailVector (arbitraryOppositePoint (v i))) :=
          congrArg (dot (general_fixedTailVector g)) (general_normal_point_head_recovers (v i) (headv i))
        _ = _ := general_fixed_tail_dot _ _
    have Q : (fun t=>dot (G t) (fun j=>w t i*Y t i j))=(fun t=>w t i*dot (G t) (Y t i)) := by
      funext t
      rw [dot_scale_right_real]
    rwa [Q,F₀] at P
  have ha₀ : RealConverges (fun t=>w t (ia 0)*hA t 0) (score A₀ A₀) := dlim EX A₀ el (ia 0)
  have ha₁ : RealConverges (fun t=>w t (ia 1)*hA t 1) (score A₀ (arbitraryOppositePoint (v (triA (b:=2) (f:=f) 1)))) := dlim EX A₀ el (ia 1)
  have hb₀ : RealConverges (fun t=>w t (ib 0)*hB t 0) (score AT B₀) := dlim FY AT fl (ib 0)
  have hb₁ : RealConverges (fun t=>w t (ib 1)*hB t 1) (score AT (arbitraryOppositePoint (v (triB (a:=2) (b:=2) (f:=f) 1)))) := dlim FY AT fl (ib 1)
  have WN i (hω : ω i=0) : RealConverges (fun t=>w t i*N t i) (coordSize (v i)) := by
    have P := weighted_site_profile_limit X (fun t=>w t i) (ω i)
      (v i) i (fun t=>AwgnFieldToolkit.le_of_lt (hw t _).1) (hwL _) (hv _)
    rw [hω,AwgnFieldToolkit.zero_add] at P
    exact P
  have hsp t : 0≤s t := AwgnFieldToolkit.le_of_lt (inverse_positive_of_positive _ (ht t))
  have c0 : 0≤C := by dsimp [C];grind
  obtain ⟨JA,α,LA,hα,mα,hLA,ba,ca,aL⟩ := opposite_convex_weights_common_tail
    hA (fun t i=>w t (ia i)) (fun t i=>N t (ia i)) s C (fun t i=>n0 t _) hsp c0
    _ _ pA aneg ha₀ ha₁ (fun i=>coordSize (v (ia i))) (fun i=>WN _ (hhA i))
    (fun i=>site_l1_positive_of_nonzero _ (hnzA i)) (fun i=>hshr (ia i))
  obtain ⟨JB,β,LB,hβ,mβ,hLB,bb,cb,bL⟩ := opposite_convex_weights_common_tail
    hB (fun t i=>w t (ib i)) (fun t i=>N t (ib i)) s C (fun t i=>n0 t _) hsp c0
    _ _ pp bneg hb₀ hb₁ (fun i=>coordSize (v (ib i))) (fun i=>WN _ (hhB i))
    (fun i=>site_l1_positive_of_nonzero _ (hnzB i)) (fun i=>hshr (ib i))
  let J := JA+JB+J₀
  let τ := fun t=>t+J
  let τA := fun t=>t+(JB+J₀)
  let τB := fun t=>t+(JA+J₀)
  have ta t : τA t+JA=τ t := by dsimp [τA,τ,J];omega
  have tb t : τB t+JB=τ t := by dsimp [τB,τ,J];omega
  have sh (u : Nat→R) (v : R) (hu : RealConverges u v) : RealConverges (fun t=>u (τ t)) v :=
    convergence_after_common_tail _ _ hu J
  let aa := fun t=>α (τA t)
  let bbeta := fun t=>β (τB t)
  have ca' t : finSum (fun i=>aa t i*hA (τ t) i)=0 := by
    have Kk := ca (τA t)
    rwa [ta] at Kk
  have cb' t : finSum (fun i=>bbeta t i*hB (τ t) i)=0 := by
    have Kk := cb (τB t)
    rwa [tb] at Kk
  have ampA := opposite_normalized_weighted_amplitude aa (fun t i=>w (τ t) (ia i)) (fun t i=>hA (τ t) i)
    _ _ pA aneg (fun t=>mα (τA t)) ca'
    (fun i=>by have P:=sh _ _ (hwL (ia i));rwa [hhA i] at P)
    (fun t i=>(hw (τ t) (ia i)).1) (sh _ _ ha₀) (sh _ _ ha₁)
  have ampB := opposite_normalized_weighted_amplitude bbeta (fun t i=>w (τ t) (ib i)) (fun t i=>hB (τ t) i)
    _ _ pp bneg (fun t=>mβ (τB t)) cb'
    (fun i=>by have P:=sh _ _ (hwL (ib i));rwa [hhB i] at P)
    (fun t i=>(hw (τ t) (ib i)).1) (sh _ _ hb₀) (sh _ _ hb₁)
  have geom t := grouped_cross_signed_orthogonality (V (τ t)) (hhead (τ t)) (hind (τ t))
    (fun i=>X (τ t) (ia i)) (fun i=>X (τ t) (ib i)) (aa t) (bbeta t) A₀.x A₀.y ρ Nz (orientation_sign_square _)
    (ca' t) (cb' t)
  have LZ r k : RealConverges (fun t=>Y t (ir r) k) (v (ir r) k) := by
    have L := proj (ir r) k
    have Eq : (fun t=>w t (ir r)*Y t (ir r) k)=(fun t=>Y t (ir r) k) := by
      funext t
      change w t (ir r)*Y t (ir r) k=Y t (ir r) k
      rw [hfin t r]
      grind
    rwa [Eq] at L
  have LX r k : RealConverges (fun t=>X t (ir r) k) (v (ir r) k) := by
    have L := hv (ir r) k
    have Eq : (fun t=>w t (ir r)*X t (ir r) k)=(fun t=>X t (ir r) k) := by
      funext t
      change w t (ir r)*X t (ir r) k=X t (ir r) k
      rw [hfin t r]
      grind
    rwa [Eq] at L
  have nZ r : RealConverges (fun t=>N t (ir r)) (1+coordSize (v (ir r))) :=
    limit_add _ _ _ _ (limit_const 1) (coord_size_general_limit _ _ (LX r))
  have cp t i j (ne : i≠j) : dot (X t i) (X t j)≤K := by
    obtain ⟨W,Y,U,Z⟩ := cap t i j ne
    have P := (physical_pair_sharp_box (x t) (y t) (T t) K W Y U Z).1
    change 0≤K-dot (X t i) (X t j) at P
    grind
  have pol i (r : Fin f) (ω0 : ω i=0) (ine : i≠ir r) :
      score (arbitraryOppositePoint (v i)) (arbitraryOppositePoint (v (ir r)))≤0 := by
    rw [←arbitrary_opposite_point_score (headv i)]
    have P := limit_mul _ _ _ _ (hwL i) (hwL (ir r))
    rw [ω0,AwgnFieldToolkit.zero_mul] at P
    exact mixed_scale_cross_limit_nonpositive X w v K
      (fun t i=>AwgnFieldToolkit.le_of_lt (hw t i).1) cp hv ine P
  have a_ne (i : Fin 2) (r : Fin f) : ia i≠ir r := by
    intro E
    have H := congrArg Fin.val E
    change i.val=4+r.val at H
    omega
  have b_ne (i : Fin 2) (r : Fin f) : ib i≠ir r := by
    intro E
    have H := congrArg Fin.val E
    change 2+i.val=4+r.val at H
    omega
  have fz r : (arbitraryOppositePoint (v (ir r))).x=0 ∧
      (arbitraryOppositePoint (v (ir r))).y=0 := by
    let u := arbitraryOppositePoint (v (ir r))
    have ha : score A₀ u=0 := planar_opposite_finite_polar _ _ _ hopA
      (pol (ia 0) r (hhA 0) (a_ne 0 r)) (pol (ia 1) r (hhA 1) (a_ne 1 r))
    have hb : score B₀ u=0 := planar_opposite_finite_polar _ _ _ hopB
      (pol (ib 0) r (hhB 0) (b_ne 0 r)) (pol (ib 1) r (hhB 1) (b_ne 1 r))
    have XD : perp A₀ B₀*u.x=0 := by
      have J := congrArg (fun t : R=>t*B₀.y) ha
      have K := congrArg (fun t : R=>t*A₀.y) hb
      unfold perp score at *
      grind
    have YD : perp A₀ B₀*u.y=0 := by
      have J := congrArg (fun t : R=>t*B₀.x) ha
      have K := congrArg (fun t : R=>t*A₀.x) hb
      unfold perp score at *
      grind
    have hdet : perp A₀ B₀≠0 := ori
    change u.x=0 ∧ u.y=0
    constructor <;> grind
  have rz r j : RealConverges (fun t=>dot (X t (ir r)) (X t (ir j))) 0 := by
    have G := limit_dot _ _ _ _ (LX r) (LX j)
    have E : dot (v (ir r)) (v (ir j))=0 := by
      rw [arbitrary_opposite_point_score (headv (ir r))]
      have K := fz r
      unfold score
      grind
    rwa [E] at G
  have aSmall : RealConverges (fun t=>(2*C*finSum (fun i=>aa t i*N (τ t) (ia i)))*
      s (τ t)*s (τ t)*LA (τA t)) 0 := by
    have L := convergence_after_common_tail _ _ aL (JB+J₀)
    change RealConverges (fun t=>(2*C*finSum (fun i=>aa t i*N (τA t+JA) (ia i)))*
      s (τA t+JA)*s (τA t+JA)*LA (τA t)) 0 at L
    simpa only [ta] using L
  have bSmall : RealConverges (fun t=>(2*C*finSum (fun i=>bbeta t i*N (τ t) (ib i)))*
      s (τ t)*s (τ t)*LB (τB t)) 0 := by
    have L := convergence_after_common_tail _ _ bL (JA+J₀)
    change RealConverges (fun t=>(2*C*finSum (fun i=>bbeta t i*N (τB t+JB) (ib i)))*
      s (τB t+JB)*s (τB t+JB)*LB (τB t)) 0 at L
    simpa only [tb] using L
  have Aweights t i : N (τ t) (ia i)≤LA (τA t)*aa t i := by
    have L := ba (τA t) i
    rwa [ta] at L
  have Bweights t i : N (τ t) (ib i)≤LB (τB t)*bbeta t i := by
    have L := bb (τB t) i
    rwa [tb] at L
  have lower := general_physical_four_ray_both_sides (fun t=>x (τ t)) (fun t=>y (τ t)) (fun t=>T (τ t))
    (fun t=>LA (τA t)) (fun t=>LB (τB t)) K (fun t=>ht (τ t)) hk
    (fun t=>hLA (τA t)) (fun t=>hLB (τB t)) (fun t=>hu (τ t)) (fun t=>cap (τ t))
    aa bbeta (fun t=>hα (τA t)) (fun t=>mα (τA t)) (fun t=>hβ (τB t)) (fun t=>mβ (τB t))
    (fun t=>hind (τ t)) (fun t=>EX (τ t)) (fun t=>FY (τ t)) e fv (fun r=>v (ir r)) (fun r=>1+coordSize (v (ir r)))
    (fun k=>sh _ _ (el k)) (fun k=>sh _ _ (fl k)) φ hφ0 hφ1 Aweights Bweights
    (fun t=>zsmall (τ t) (by dsimp [τ,J];omega)) (fun i=>sh _ _ (hshr i))
    aSmall bSmall (fun t=>(geom t).2.2) (fun t=>(geom t).1) (fun t=>(geom t).2.1)
    ampA ampB (fun r k=>sh _ _ (LZ r k)) (fun r=>sh _ _ (nZ r)) (fun r j=>sh _ _ (rz r j))
  intro ε he
  obtain ⟨N,H⟩ := lower ε he
  refine ⟨N+J,fun t ht=>?_⟩
  have Rr := H (t-J) (by omega)
  have Eq : τ (t-J)=t := by dsimp [τ];omega
  rwa [Eq] at Rr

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
