import AWGNGeneralFourRayCanonical

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates basisVec finSum CoordinateIndependent dot_comm)
open PlanarAux (score perp)

set_option maxHeartbeats 1300000 in
theorem owned_four_ray_geometry {m f : Nat}
    (V : Nat→Fin m→Fin (m+2)→R)
    (hind : ∀ t,CoordinateIndependent (V t))
    (hhead : ∀ t,TrivialKernel (normalHead (V t)))
    (ha : ∀ j k,RealConverges (fun t=>V t j k) (basisVec (Fin.castAdd 2 j) k))
    (X : Nat→Fin (4+f)→Fin (m+2)→R)
    (w N : Nat→Fin (4+f)→R) (ω mass : Fin (4+f)→R) (s : Nat→R) (C : R)
    (n0 : ∀ t i,0≤N t i) (hsp : ∀ t,0≤s t) (c0 : 0≤C)
    (hw : ∀ t i,0<w t i) (hwL : ∀ i,RealConverges (fun t=>w t i) (ω i))
    (hshr : ∀ i,RealConverges (fun t=>s t*N t i) 0)
    (hhA : ∀ i : Fin 2,ω (triA (a:=2) (b:=2) (f:=f) i)=0)
    (hhB : ∀ i : Fin 2,ω (triB (a:=2) (b:=2) (f:=f) i)=0)
    (mpA : ∀ i : Fin 2,0<mass (triA (a:=2) (b:=2) (f:=f) i))
    (mpB : ∀ i : Fin 2,0<mass (triB (a:=2) (b:=2) (f:=f) i))
    (WN : ∀ i,RealConverges (fun t=>w t i*N t i) (mass i))
    (hfin : ∀ t r,w t (triF (a:=2) (b:=2) r)=1)
    (v : Fin (4+f)→Fin (m+2)→R) (headv : ∀ i (j : Fin m),v i (Fin.castAdd 2 j)=0)
    (proj : ∀ i j,RealConverges (fun t=>w t i*orthogonalResidual (V t) (hind t) (X t i) j) (v i j))
    (hv : ∀ i j,RealConverges (fun t=>w t i*X t i j) (v i j))
    (hnzA : ∀ i : Fin 2,∃ j,v (triA (a:=2) (b:=2) (f:=f) i) j≠0)
    (hopA : PlanarAux.OppositePlanarRays (arbitraryOppositePoint (v (triA (a:=2) (b:=2) (f:=f) 0))) (arbitraryOppositePoint (v (triA (a:=2) (b:=2) (f:=f) 1))))
    (hopB : PlanarAux.OppositePlanarRays (arbitraryOppositePoint (v (triB (a:=2) (b:=2) (f:=f) 0))) (arbitraryOppositePoint (v (triB (a:=2) (b:=2) (f:=f) 1))))
    (ori : perp (arbitraryOppositePoint (v (triA (a:=2) (b:=2) (f:=f) 0))) (arbitraryOppositePoint (v (triB (a:=2) (b:=2) (f:=f) 0)))≠0)
    (polA : ∀ i : Fin 2,∀ r : Fin f,score
       (arbitraryOppositePoint (v (triA (a:=2) (b:=2) (f:=f) i)))
       (arbitraryOppositePoint (v (triF (a:=2) (b:=2) r)))≤0)
    (polB : ∀ i : Fin 2,∀ r : Fin f,score
       (arbitraryOppositePoint (v (triB (a:=2) (b:=2) (f:=f) i)))
       (arbitraryOppositePoint (v (triF (a:=2) (b:=2) r)))≤0) :
    ∃ J : Nat, ∃ (α β : Nat→Fin 2→R) (LA LB : Nat→R) (E F : Nat→Fin (m+2)→R) (e0 f0 : Fin (m+2)→R),
      let τ := fun t : Nat=>t+J
      let ia := triA (a:=2) (b:=2) (f:=f)
      let ib := triB (a:=2) (b:=2) (f:=f)
      let ir := triF (a:=2) (b:=2) (f:=f)
      let Y := fun t i=>orthogonalResidual (V t) (hind t) (X t i)
      let ar := fun t=>orthogonalResidual (V (τ t)) (hind (τ t)) (coordinates (fun i=>X (τ t) (ia i)) (α t))
      let br := fun t=>orthogonalResidual (V (τ t)) (hind (τ t)) (coordinates (fun i=>X (τ t) (ib i)) (β t))
      (∀ t i,0≤α t i) ∧ (∀ t,finSum (α t)=1) ∧ (∀ t,0≤LA t) ∧
      (∀ t i,0≤β t i) ∧ (∀ t,finSum (β t)=1) ∧ (∀ t,0≤LB t) ∧
      (∀ t i,N (τ t) (ia i)≤LA t*α t i) ∧ (∀ t i,N (τ t) (ib i)≤LB t*β t i) ∧
      RealConverges (fun t=>(2*C*finSum (fun i=>α t i*N (τ t) (ia i)))*s (τ t)*s (τ t)*LA t) 0 ∧
      RealConverges (fun t=>(2*C*finSum (fun i=>β t i*N (τ t) (ib i)))*s (τ t)*s (τ t)*LB t) 0 ∧
      (∀ t,dot (ar t) (br t)=0) ∧
      (∀ t,∃ c:R,ar t=(fun j=>c*F t j)) ∧ (∀ t,∃ c:R,br t=(fun j=>c*E t j)) ∧
      (∀ j,RealConverges (fun t=>E t j) (e0 j)) ∧ (∀ j,RealConverges (fun t=>F t j) (f0 j)) ∧
      DivergesPositively (fun t=>α t 0*dot (E t) (Y (τ t) (ia 0))) ∧
      DivergesPositively (fun t=>β t 0*dot (F t) (Y (τ t) (ib 0))) ∧
      (∀ r j,RealConverges (fun t=>Y (τ t) (ir r) j) 0) ∧
      (∀ r j,RealConverges (fun t=>X (τ t) (ir r) j) 0) := by
  let Y := fun t i=>orthogonalResidual (V t) (hind t) (X t i)
  let ia := triA (a:=2) (b:=2) (f:=f)
  let ib := triB (a:=2) (b:=2) (f:=f)
  let ir := triF (a:=2) (b:=2) (f:=f)
  let A₀ := arbitraryOppositePoint (v (triA (a:=2) (b:=2) (f:=f) 0))
  let B₀ := arbitraryOppositePoint (v (triB (a:=2) (b:=2) (f:=f) 0))
  let ρ := orientationSign (perp A₀ B₀)
  let AT := signedPerpPoint ρ A₀
  let EX := fun t=>normalRotateE (normalGraphX (V t) (hhead t)) (normalGraphY (V t) (hhead t)) A₀.x A₀.y
  let FY := fun t j=>ρ*normalRotateF (normalGraphX (V t) (hhead t)) (normalGraphY (V t) (hhead t)) A₀.x A₀.y j
  let e := general_fixedTailVector (m:=m) A₀
  let fv := general_fixedTailVector (m:=m) AT
  have ⟨el,flraw⟩ := general_normal_rotate_canonical_limits V hhead ha A₀
  have fl j : RealConverges (fun t=>FY t j) (fv j) := by
    have H := limit_mul _ _ _ _ (limit_const ρ) (flraw j)
    change RealConverges (fun t=>FY t j) (ρ*general_fixedTailVector ⟨-A₀.y,A₀.x⟩ j) at H
    rwa [general_signed_perp_fixed_tail] at H
  have pA : 0<score A₀ A₀ := by
    change 0<score (arbitraryOppositePoint (v (triA (a:=2) (b:=2) (f:=f) 0))) (arbitraryOppositePoint (v (triA (a:=2) (b:=2) (f:=f) 0)))
    rw [←arbitrary_opposite_point_score (headv (triA (a:=2) (b:=2) (f:=f) 0))]
    have H := AwgnFieldProjection.dot_self_nonneg (v (triA (a:=2) (b:=2) (f:=f) 0))
    by_cases E : dot (v (triA (a:=2) (b:=2) (f:=f) 0)) (v (triA (a:=2) (b:=2) (f:=f) 0))=0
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
  have dlim (G : Nat→Fin (m+2)→R) (g : PlanarAux.Point)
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
  have ha₁ : RealConverges (fun t=>w t (ia 1)*hA t 1) (score A₀ (arbitraryOppositePoint (v (triA (a:=2) (b:=2) (f:=f) 1)))) := dlim EX A₀ el (ia 1)
  have hb₀ : RealConverges (fun t=>w t (ib 0)*hB t 0) (score AT B₀) := dlim FY AT fl (ib 0)
  have hb₁ : RealConverges (fun t=>w t (ib 1)*hB t 1) (score AT (arbitraryOppositePoint (v (triB (a:=2) (b:=2) (f:=f) 1)))) := dlim FY AT fl (ib 1)
  obtain ⟨JA,α,LA,hα,mα,hLA,ba,ca,aL⟩ := opposite_convex_weights_common_tail
    hA (fun t i=>w t (ia i)) (fun t i=>N t (ia i)) s C (fun t i=>n0 t _) hsp c0
    _ _ pA aneg ha₀ ha₁ (fun i=>mass (ia i)) (fun i=>WN (ia i))
    mpA (fun i=>hshr (ia i))
  obtain ⟨JB,β,LB,hβ,mβ,hLB,bb,cb,bL⟩ := opposite_convex_weights_common_tail
    hB (fun t i=>w t (ib i)) (fun t i=>N t (ib i)) s C (fun t i=>n0 t _) hsp c0
    _ _ pp bneg hb₀ hb₁ (fun i=>mass (ib i)) (fun i=>WN (ib i))
    mpB (fun i=>hshr (ib i))
  let J := JA+JB
  let τ := fun t=>t+J
  let τA := fun t=>t+(JB)
  let τB := fun t=>t+(JA)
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
    (fun t i=>hw (τ t) (ia i)) (sh _ _ ha₀) (sh _ _ ha₁)
  have ampB := opposite_normalized_weighted_amplitude bbeta (fun t i=>w (τ t) (ib i)) (fun t i=>hB (τ t) i)
    _ _ pp bneg (fun t=>mβ (τB t)) cb'
    (fun i=>by have P:=sh _ _ (hwL (ib i));rwa [hhB i] at P)
    (fun t i=>hw (τ t) (ib i)) (sh _ _ hb₀) (sh _ _ hb₁)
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
  have fz r : (arbitraryOppositePoint (v (ir r))).x=0 ∧
      (arbitraryOppositePoint (v (ir r))).y=0 := by
    let u := arbitraryOppositePoint (v (ir r))
    have ha : score A₀ u=0 := planar_opposite_finite_polar _ _ _ hopA
      (polA 0 r) (polA 1 r)
    have hb : score B₀ u=0 := planar_opposite_finite_polar _ _ _ hopB
      (polB 0 r) (polB 1 r)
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
  have aSmall : RealConverges (fun t=>(2*C*finSum (fun i=>aa t i*N (τ t) (ia i)))*
      s (τ t)*s (τ t)*LA (τA t)) 0 := by
    have L := convergence_after_common_tail _ _ aL (JB)
    change RealConverges (fun t=>(2*C*finSum (fun i=>aa t i*N (τA t+JA) (ia i)))*
      s (τA t+JA)*s (τA t+JA)*LA (τA t)) 0 at L
    simpa only [ta] using L
  have bSmall : RealConverges (fun t=>(2*C*finSum (fun i=>bbeta t i*N (τ t) (ib i)))*
      s (τ t)*s (τ t)*LB (τB t)) 0 := by
    have L := convergence_after_common_tail _ _ bL (JA)
    change RealConverges (fun t=>(2*C*finSum (fun i=>bbeta t i*N (τB t+JB) (ib i)))*
      s (τB t+JB)*s (τB t+JB)*LB (τB t)) 0 at L
    simpa only [tb] using L
  have Aweights t i : N (τ t) (ia i)≤LA (τA t)*aa t i := by
    have L := ba (τA t) i
    rwa [ta] at L
  have Bweights t i : N (τ t) (ib i)≤LB (τB t)*bbeta t i := by
    have L := bb (τB t) i
    rwa [tb] at L

  have vz r j : v (ir r) j=0 := by
    refine Fin.addCases (fun i=>headv (ir r) i) (fun i=>?_) j
    have h : i=0 ∨ i=1 := by omega
    rcases h with h|h <;> subst i
    · exact (fz r).1
    · exact (fz r).2
  refine ⟨J,aa,bbeta,fun t=>LA (τA t),fun t=>LB (τB t),fun t=>EX (τ t),fun t=>FY (τ t),e,fv,
    (fun t=>hα (τA t)),(fun t=>mα (τA t)),(fun t=>hLA (τA t)),
    (fun t=>hβ (τB t)),(fun t=>mβ (τB t)),(fun t=>hLB (τB t)),
    Aweights,Bweights,aSmall,bSmall,(fun t=>(geom t).2.2),(fun t=>(geom t).1),(fun t=>(geom t).2.1),
    (fun j=>sh _ _ (el j)),(fun j=>sh _ _ (fl j)),ampA,ampB,
    (fun r j=>by simpa only [vz] using sh _ _ (LZ r j)),(fun r j=>by simpa only [vz] using sh _ _ (LX r j))⟩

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
