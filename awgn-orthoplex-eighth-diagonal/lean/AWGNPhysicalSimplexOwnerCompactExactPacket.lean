import AWGNPhysicalSimplexOwnerPrepare
import AWGNMacroCompactManyTests
import AWGNDualThreeBlockScales

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_pos div_mul_cancel le_trans mul_le_mul_of_nonneg_left)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 4200000 in
theorem physical_simplex_owner_compact_exact_packet {m n d k : Nat}
    (W : Nat→Fin n→Fin d→R) (W0 : Fin n→Fin d→R)
    (hW : ∀ t,CoordinateIndependent (W t)) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (o : Fin n→CentroidBlock m) (A : Fin (k+1)→CentroidBlock m)
    (Z : Nat→CentroidBlock m→Fin d→R) (good : CentroidBlock m→Prop)
    (og : ∀ i,good (o i)) (ag : ∀ i,good (A i))
    (s : Nat→R) (K H Q S G : R) (s0 : ∀ t,0≤s t) (H0 : 0≤H) (Q0 : 0≤Q) (S0 : 0≤S) (G0 : 0≤G)
    (ω : CentroidBlock m→R) (v0 : CentroidBlock m→Fin d→R)
    (v : Fin (k+1)→Fin d→R) (l : Fin (k+1)→R)
    (lp : ∀ i,0<l i) (lm : finSum l=1) (lz : coordinates v l=(fun _=>0))
    (aff : ∀ c : Fin (k+1)→R,finSum c=0→coordinates v c=(fun _=>0)→∀ i,c i=0) :
    let N := fun t D=>centroidRawProfile (Z t D)
    let u := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z t (A i)) 0
    (∀ i j,RealConverges (fun t=>u t i*Z t (A i) j) (v i j)) →
    (∀ D,good D→RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0) (ω D)) →
    (∀ D,good D→∀ j,RealConverges (fun t=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0*Z t D j) (v0 D j)) →
    (∀ D,good D→RealConverges (fun t=>s t*N t D) 0) →
    (∀ t i j,realAbs (axisDefect (W t) i j)≤(H*(s t*s t))*N t (o i)*N t (o j)) →
    (∀ t D,good D→∀ j,realAbs (dot (Z t D) (W t j))≤(Q*s t)*N t D*N t (o j)) →
    (∀ t,(H*(s t*s t))*finSum (fun i=>N t (o i)*N t (o i))≤1/2) →
    (∀ t i j,o i≠o j→realAbs (axisDefect (W t) i j)≤(G*(s t*s t))*(K-dot (Z t (o i)) (Z t (o j)))) →
    (∀ t i D,good D→o i≠D→realAbs (dot (W t i) (Z t D))≤(S*s t)*(K-dot (Z t (o i)) (Z t D))) →
    (∀ t D E,good D→good E→D≠E→dot (Z t D) (Z t E)≤K) →
    ∃ τ : Nat→Nat,StrictSteps τ ∧
    ∃ r : Nat,∃ p : Fin r→Fin n,∃ ρ : Fin r→Fin (k+1),(∀ i,o (p i)=A (ρ i)) ∧
    (∀ i,(∃ j,o i=A j)→∃ q,p q=i) ∧ (∀ i j,p i=p j→i=j) ∧ ∃ h : ∀ t,CoordinateIndependent (fun j=>W t (p j)),
    ∃ α lam : Nat→Fin (k+1)→R,∃ LA : Nat→R,
      (∀ t i,0<α t i) ∧ (∀ t,finSum (α t)=1) ∧ (∀ t,0≤LA t) ∧
      (∀ t i,N (τ t) (A i)≤LA t*α t i) ∧
      RealConverges (fun t=>s (τ t)*s (τ t)*LA t*finSum (fun i=>α t i*N (τ t) (A i))) 0 ∧
      (∀ t i,0<lam t i) ∧ (∀ i,RealConverges (fun t=>lam t i) (l i)) ∧
      let den := fun t=>finSum (fun i=>lam t i*u (τ t) i)
      (∀ t,0<den t) ∧ (∀ t i,α t i=lam t i*u (τ t) i/den t) ∧
      let Y := fun t i=>orthogonalResidual (fun j=>W t (p j)) (h t) (Z t (A i))
      let U := fun t=>coordinates (fun i=>Z (τ t) (A i)) (α t)
      let P := fun t=>orthogonalResidual (fun j=>W (τ t) (p j)) (h (τ t)) (U t)
      let w := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
      (∀ i j,RealConverges (fun t=>u t i*Y t i j) (v i j)) ∧
      (∀ t (i : Fin k),dot (fun j=>u (τ t) i.succ*Y (τ t) i.succ j) (P t)=0) ∧
      ∃ a : Nat→R, (∀ t,0≤a t) ∧ RealConverges a 0 ∧
        (∀ t D,good D→(∀ i,D≠A i)→dot (U t) (Z (τ t) D)≤K ∧
          realAbs (dot (U t) (Z (τ t) D)-dot (P t) (Z (τ t) D))≤a t*(K-dot (U t) (Z (τ t) D))) ∧
      ∃ e Bcoef : Nat→R,
        (∀ t,0≤e t) ∧ RealConverges e S ∧
        (∀ t,0≤Bcoef t) ∧ RealConverges (fun t=>s (τ t)*s (τ t)*Bcoef t) 0 ∧
        (∀ t i,(∀ j,o i≠A j)→
          realAbs (dot (W (τ t) i) (P t))≤s (τ t)*e t*(K-dot (U t) (Z (τ t) (o i)))) ∧
        (∀ t i,realAbs (projectionCoefficients (fun j=>W (τ t) (p j)) (h (τ t)) (U t) i)≤
          s (τ t)*Bcoef t*α t (ρ i)) ∧
      ∃ L : R,∃ vM : Fin d→R,0≤L ∧ RealConverges w L ∧
        (∀ j,RealConverges (fun t=>w t*P t j) (vM j)) ∧ L+coordSize vM=1 ∧
        (∀ i,dot (W0 i) vM=0) ∧ ∀ i : Fin k,dot (v i.succ) vM=0 := by
  intro N inv vl wl vL shr gc xc sm gs xs cap
  obtain ⟨J,r,p,ρ,po,pc,pi,h,α,lam,LA,ap,am,LA0,LAi,LAl,lamP,lamL,denP,density,yl,orth⟩ :=
    physical_simplex_owner_prepare W W0 hW WL o A Z good og ag s K H Q S G s0 H0 Q0 S0 G0
      v l lp lm lz aff vl shr gc xc sm gs xs cap
  let Z' := fun t=>Z (t+J)
  let W' := fun t=>W (t+J)
  let s' := fun t=>s (t+J)
  let Y := fun t i=>orthogonalResidual (fun j=>W t (p j)) (h t) (Z t (A i))
  let U := fun t=>coordinates (fun i=>Z' t (A i)) (α t)
  let P := fun t=>orthogonalResidual (fun j=>W' t (p j)) (h (t+J)) (U t)
  let Rm := fun t (i : Fin k) j=>inv (t+J) i.succ*Y (t+J) i.succ j
  let fac := fun t=>s' t*s' t*LA t*finSum (fun i=>α t i*N (t+J) (A i))
  let a := fun t=>(2*Q*S*(r:R))*fac t
  let f := fun t=>S+(2*Q*G*(r:R))*fac t
  let b := fun t=>s' t*f t
  have JL (X : Nat→R) (x : R) (H : RealConverges X x) := convergence_after_common_tail _ _ H J
  have fnon t : 0≤fac t := by
    have n := AwgnFieldProjection.finSum_nonneg (fun i=>α t i*N (t+J) (A i))
      (fun i=>mul_nonneg (le_of_lt (ap t i)) (centroid_raw_profile_nonneg _))
    exact mul_nonneg (mul_nonneg (mul_nonneg (s0 _) (s0 _)) (LA0 t)) n
  have a0 t : 0≤a t := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (show (0:R)≤2 by grind only) Q0) S0)
    (nat_real_nonnegative r)) (fnon t)
  have aL := dual_scale_const_limit _ (2*Q*S*(r:R)) LAl
  have f0 t : 0≤f t := by
    have J := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (show (0:R)≤2 by grind only) Q0) G0)
      (nat_real_nonnegative r)) (fnon t)
    dsimp [f]
    grind only
  have fL : RealConverges f S := by
    simpa only [AwgnFieldToolkit.add_zero] using limit_add _ _ _ _ (limit_const S)
      (dual_scale_const_limit _ (2*Q*G*(r:R)) LAl)
  have b0 t : 0≤b t := mul_nonneg (s0 _) (f0 t)
  have charge t := physical_scaled_own_row_charge (W' t) (Z' t) o p pi (h (t+J)) A ρ po good og ag
    (α t) (α t) K (s' t) H Q S G 1 (LA t) (s0 _) H0 Q0 S0 G0 (by grind only) (LA0 t)
    (fun i=>le_of_lt (ap t i)) (am t) (fun i=>le_of_lt (ap t i)) (fun i=>by grind only)
    (LAi t) (gc (t+J)) (fun i=>xc (t+J) _ (ag i)) (sm (t+J)) (gs (t+J)) (xs (t+J))
    (fun D dg no i=>cap (t+J) _ _ (ag i) dg (Ne.symm (no i)))
  have ext t D (dg : good D) (no : ∀ i,D≠A i) : dot (U t) (Z' t D)≤K ∧
      realAbs (dot (U t) (Z' t D)-dot (P t) (Z' t D))≤a t*(K-dot (U t) (Z' t D)) := by
    refine ⟨centroid_dot_cap _ _ _ _ (am t) (fun i=>le_of_lt (ap t i))
      (fun i=>cap (t+J) _ _ (ag i) dg (Ne.symm (no i))),?_⟩
    have H := (charge t).1 D dg no
    change realAbs (dot (U t) (Z' t D)-dot (P t) (Z' t D))≤_ at H
    exact le_trans H (by dsimp [a,fac,s'];grind only)
  have ax t i (no : ∀ j,o i≠A j) : realAbs (dot (W' t i) (P t))≤b t*(K-dot (U t) (Z' t (o i))) := by
    have H := (charge t).2 i no
    change realAbs (dot (W' t i) (P t))≤_ at H
    exact le_trans H (by dsimp [b,f,fac,s'];grind only)
  let g := fun t i=>compactSiteWeight (fun _ : Fin 1=>Z' t (o i)) 0
  have gp t i : 0<g t i := compact_weight_positive _ _
  have bf i : RealConverges (fun t=>b t/g t i) 0 := by
    have L := limit_mul _ _ _ _ fL (JL _ _ (shr _ (og i)))
    rw [AwgnFieldToolkit.mul_zero] at L
    have E : (fun t=>f t*(s (t+J)*N (t+J) (o i)))=(fun t=>b t/g t i) := by
      funext t
      have H : g t i*N (t+J) (o i)=1 := compact_weight_profile_mass _ _
      have D := div_mul_cancel (a:=b t) (show g t i≠0 by have H:=gp t i;grind only)
      have R := congrArg (fun x:R=>x*N (t+J) (o i)) D
      dsimp [b,s'] at *
      grind only
    rwa [E] at L
  obtain ⟨σ,ss,L,vM,L0,wL,mL,mass,wn,en⟩ := owner_macro_compact_many_tests U P Rm W' (fun t i=>Z' t (o i))
    W0 (fun i=>v0 (o i)) g (fun i=>ω (o i)) a b K (fun i=>∃ j,o i=A j) (fun i=>v i.succ)
    (fun i j=>JL _ _ (WL i j)) aL b0
    (fun t i ex=>by obtain ⟨j,E⟩:=pc i ex;rw [←E];exact orthogonal_residual_spec _ _ _ _)
    (fun t i _=>gp t i) (fun i _=>JL _ _ (wl _ (og i))) (fun i _=>bf i)
    (fun i _ j=>JL _ _ (vL _ (og i) j))
    (fun t i no=>(ext t _ (og i) (fun j E=>no ⟨j,E⟩)).1)
    (fun t i no=>(ext t _ (og i) (fun j E=>no ⟨j,E⟩)).2)
    (fun t i no=>ax t i (fun j E=>no ⟨j,E⟩)) (fun i j=>JL _ _ (yl i.succ j)) orth
  have SL (X : Nat→R) (x : R) (H : RealConverges X x) := limit_along_strict_steps X x H σ ss
  let ma := fun t=>finSum (fun i=>α t i*N (t+J) (A i))
  let cc := fun t=>2*Q*ma t*LA t
  have ma0 t : 0≤ma t := AwgnFieldProjection.finSum_nonneg _ (fun i=>
    mul_nonneg (le_of_lt (ap t i)) (centroid_raw_profile_nonneg _))
  have q2 : 0≤2*Q := mul_nonneg (show (0:R)≤2 by grind only) Q0
  have cc0 t : 0≤cc t := mul_nonneg (mul_nonneg q2 (ma0 t)) (LA0 t)
  have ccL : RealConverges (fun t=>s (t+J)*s (t+J)*cc t) 0 := by
    have X := dual_scale_const_limit _ (2*Q) LAl
    have E : (fun t=>2*Q*(s (t+J)*s (t+J)*LA t*finSum (fun i=>α t i*N (t+J) (A i))))=
        (fun t=>s (t+J)*s (t+J)*cc t) := by funext t;dsimp [cc,ma];grind only
    rwa [E] at X
  have coef t i : realAbs (projectionCoefficients (fun j=>W' t (p j)) (h (t+J)) (U t) i)≤
      s (t+J)*cc t*α t (ρ i) := by
    have H := physical_dominated_own_projection_coefficients (W' t) (Z' t) o p pi (h (t+J)) A (α t) (α t)
      (s' t) H Q 1 (s0 _) H0 Q0 (by grind only) (fun i=>le_of_lt (ap t i)) (fun i=>by grind only)
      (gc (t+J)) (fun i=>xc (t+J) _ (ag i)) (sm (t+J)) i
    have L := LAi t (ρ i)
    have T := mul_le_mul_of_nonneg_left L (mul_nonneg (s0 (t+J)) (mul_nonneg q2 (ma0 t)))
    rw [po] at H
    exact le_trans H (by dsimp [cc,ma,s'] at *;grind only)
  exact ⟨fun t=>σ t+J,fun t=>Nat.add_lt_add_right (ss t) J,r,p,ρ,po,pc,pi,h,
    fun t=>α (σ t),fun t=>lam (σ t),fun t=>LA (σ t),fun t=>ap _,fun t=>am _,fun t=>LA0 _,
    fun t=>LAi _,SL _ _ LAl,fun t=>lamP _,fun i=>SL _ _ (lamL i),fun t=>denP _,fun t=>density _,yl,fun t i=>orth (σ t) i,
    fun t=>a (σ t),fun t=>a0 _,SL _ _ aL,fun t=>ext (σ t),fun t=>f (σ t),fun t=>cc (σ t),fun t=>f0 _,SL _ _ fL,
    fun t=>cc0 _,SL _ _ ccL,fun t=>ax (σ t),fun t=>coef (σ t),L,vM,L0,wL,mL,mass,wn,en⟩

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
