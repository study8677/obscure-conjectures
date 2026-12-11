import AWGNPhysicalOppositePairCompactFour
import AWGNPhysicalOppositePairCoefficientsFour
import AWGNTwoOwnerExternalCross

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent basisVec)
open AwgnFieldToolkit (mul_nonneg le_of_lt)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 2400000 in
theorem physical_single_opposite_pair_covering_packet_four {m n : Nat}
    (W : Nat→Fin n→Fin (n+4)→R) (W0 : Fin n→Fin (n+4)→R)
    (hW : ∀ t,CoordinateIndependent (W t)) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (o : Fin n→CentroidBlock m) (A : Fin 2→CentroidBlock m)
    (Z : Nat→CentroidBlock m→Fin (n+4)→R) (good : CentroidBlock m→Prop)
    (og : ∀ i,good (o i)) (ag : ∀ i,good (A i))
    (s : Nat→R) (K H Q S G : R) (s0 : ∀ t,0≤s t) (H0 : 0≤H) (Qp : 0<Q) (S0 : 0≤S) (G0 : 0≤G)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+4)→R)
    (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D,good D→RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D,good D→∀ j,RealConverges (fun t=>w t D*Z t D j) (v D j))
    (mass : ∀ D,good D→ω D+coordSize (v D)=1)
    (az : ∀ i,ω (A i)=0) (opp : dot (v (A 1)) (v (A 0))<0)
    (B : Fin 2→CentroidBlock m) (bg : ∀ i,good (B i)) (Bd : ∀ i j,B i≠A j)
    (bz : ∀ i,ω (B i)=0) (c : R) (cp : 0<c) (bopp : ∀ j,v (B 1) j= -(c*v (B 0) j)) :
    let N := fun t D=>centroidRawProfile (Z t D)
    (∀ D,good D→RealConverges (fun t=>s t*N t D) 0) →
    (∀ t i j,realAbs (axisDefect (W t) i j)≤(H*(s t*s t))*N t (o i)*N t (o j)) →
    (∀ t D,good D→∀ j,realAbs (dot (Z t D) (W t j))≤(Q*s t)*N t D*N t (o j)) →
    (∀ t,(H*(s t*s t))*finSum (fun i=>N t (o i)*N t (o i))≤1/2) →
    (∀ t i j,o i≠o j→realAbs (axisDefect (W t) i j)≤(G*(s t*s t))*(K-dot (Z t (o i)) (Z t (o j)))) →
    (∀ t i D,good D→o i≠D→realAbs (dot (W t i) (Z t D))≤(S*s t)*(K-dot (Z t (o i)) (Z t D))) →
    (∀ t D E,good D→good E→D≠E→dot (Z t D) (Z t E)≤K) →
    ∃ τ : Nat→Nat, StrictSteps τ ∧
      ∃ r : Nat, ∃ p : Fin r→Fin n, ∃ ρ : Fin r→Fin 2, (∀ i,o (p i)=A (ρ i)) ∧ (∀ i,(∃ j,o i=A j)→∃ q,p q=i) ∧
      ∃ h : ∀ t,CoordinateIndependent (fun i=>W (τ t) (p i)),
      ∃ α : Nat→Fin 2→R, (∀ t i,0≤α t i) ∧ (∀ t,finSum (α t)=1) ∧
      ∃ LA : Nat→R,(∀ t,0≤LA t) ∧ (∀ t i,0<α t i) ∧
      (∀ t i,N (τ t) (A i)≤LA t*α t i) ∧
      RealConverges (fun t=>s (τ t)*s (τ t)*LA t*finSum (fun i=>α t i*N (τ t) (A i))) 0 ∧
      ∃ a e Bcoef : Nat→R,
      (∀ t,0≤a t) ∧ RealConverges a 0 ∧ (∀ t,0≤e t) ∧ RealConverges e S ∧
      (∀ t,0≤Bcoef t) ∧ RealConverges (fun t=>s (τ t)*s (τ t)*Bcoef t) 0 ∧
      let U := fun t=>coordinates (fun i=>Z (τ t) (A i)) (α t)
      let P := fun t=>orthogonalResidual (fun i=>W (τ t) (p i)) (h t) (U t)
      let u := fun t=>compactSiteWeight (fun _ : Fin 1=>P t) 0
      (∀ t i,realAbs (projectionCoefficients (fun j=>W (τ t) (p j)) (h t) (U t) i)≤
        (s (τ t)*Bcoef t)*α t (ρ i)) ∧
      (∀ t D,good D→(∀ i,D≠A i)→dot (U t) (Z (τ t) D)≤K ∧
        realAbs (dot (U t) (Z (τ t) D)-dot (P t) (Z (τ t) D))≤a t*(K-dot (U t) (Z (τ t) D))) ∧
      (∀ t i,(∀ j,o i≠A j)→
        realAbs (dot (W (τ t) i) (P t))≤(s (τ t)*e t)*(K-dot (U t) (Z (τ t) (o i)))) ∧
      ∃ E : Nat→Fin (n+4)→R, (∀ t,dot (E t) (P t)=0) ∧
      (∀ j,RealConverges (fun t=>E t j) (v (A 0) j)) ∧
      ∃ L : R, ∃ vM : Fin (n+4)→R,0≤L ∧ RealConverges u L ∧
        (∀ j,RealConverges (fun t=>u t*P t j) (vM j)) ∧ L+coordSize vM=1 ∧
        (∀ i,dot (W0 i) vM=0) ∧ dot (v (A 0)) vM=0 ∧ dot (v (B 0)) vM=0 := by
  intro N shr gc xc sm gs xs cap
  obtain ⟨J,r,p,ρ,po,pc,h,α,LA,α0,α1,la0,bal,budget,Rot,a,b,aa,aa0,aaL,beq,coef,Rbase,a0,b0,al,orth,rl,norm,pown,Ucap,Err,Ax,br⟩ :=
    physical_opposite_pair_owner_setup_coefficients_four W W0 hW WL o A Z good og ag s K H Q S G s0 H0 Qp S0 G0
      w ω v w0 wl vl mass az opp shr gc xc sm gs xs cap
  let ZJ := fun t=>Z (t+J)
  let U := fun t=>coordinates (fun i=>ZJ t (A i)) (α t)
  let P := fun t=>orthogonalResidual (fun i=>W (t+J) (p i)) (h (t+J)) (U t)
  let Rm := fun t j=>w (t+J) (A 0)*orthogonalResidual (fun i=>W (t+J) (p i)) (h (t+J)) (ZJ t (A 0)) j
  let g := fun t D=>compactSiteWeight (fun _ : Fin 1=>ZJ t D) 0
  have gpos t D : 0<g t D := compact_weight_positive _ _
  have JL (X : Nat→R) (x : R) (H : RealConverges X x) := convergence_after_common_tail _ _ H J
  have gL (D) (dg : good D) : RealConverges (fun t=>g t D) (ω D) ∧
      (∀ j,RealConverges (fun t=>g t D*ZJ t D j) (v D j)) :=
    inverse_profile_preserves_limits (fun t (_ : Fin 1)=>ZJ t D) (fun t=>w (t+J) D) 0 _ _
      (fun t=>w0 (t+J) D) (JL _ _ (wl D dg)) (fun j=>JL _ _ (vl D dg j)) (mass D dg)
  obtain ⟨σ,ss,L,vM,L0,cL,vL,cmass,plane⟩ := opposite_owner_macro_compact_plane_four U P Rm
    (fun t=>W (t+J)) (fun t i=>ZJ t (o i)) W0 (fun i=>v (o i))
    (fun t i=>g t (o i)) (fun i=>ω (o i)) a b K (fun i=>∃ j,o i=A j) Rot (v (A 0))
    Rbase (fun i j=>JL _ _ (WL i j)) al b0 pown (fun t i _=>gpos t _)
    (fun i _=>(gL _ (og i)).1) (fun i _=>br _ (og i)) (fun i _ j=>(gL _ (og i)).2 j)
    (fun t i no=>Ucap t _ (og i) (fun j E=>no ⟨j,E⟩))
    (fun t i no=>Err t _ (og i) (fun j E=>no ⟨j,E⟩))
    (fun t i no=>Ax t i (fun j E=>no ⟨j,E⟩)) rl orth
  let pw := fun t=>compactSiteWeight (fun _ : Fin 1=>P (σ t)) 0
  have SL (X : Nat→R) (x : R) (H : RealConverges X x) := limit_along_strict_steps X x H σ ss
  let τ := fun t=>σ t+J
  have τs : StrictSteps τ := fun t=>Nat.add_lt_add_right (ss t) J
  let bc := fun t=>2*(Q*finSum (fun i=>α t i*N (t+J) (A i)))*LA t
  have bc0 t : 0≤bc t := by
    have M := AwgnFieldProjection.finSum_nonneg (fun i=>α t i*N (t+J) (A i))
      (fun i=>mul_nonneg (α0 t i) (centroid_raw_profile_nonneg _))
    exact mul_nonneg (mul_nonneg (by grind only) (mul_nonneg (le_of_lt Qp) M)) (la0 t)
  have bcL : RealConverges (fun t=>s (t+J)*s (t+J)*bc t) 0 := by
    have H := limit_mul _ _ _ _ (limit_const (2*Q)) budget
    rw [AwgnFieldToolkit.mul_zero] at H
    have E : (fun t=>2*Q*(s (t+J)*s (t+J)*LA t*finSum (fun i=>α t i*N (t+J) (A i))))=
        (fun t=>s (t+J)*s (t+J)*bc t) := by funext t;dsimp [bc];grind only
    rwa [E] at H
  let ee := fun t=>S+G*aa t
  have ee0 t : 0≤ee t := by have H:=mul_nonneg G0 (aa0 t);dsimp [ee];grind only
  have eeL : RealConverges ee S := by
    have H := limit_mul _ _ _ _ (limit_const G) aaL
    rw [AwgnFieldToolkit.mul_zero] at H
    simpa only [AwgnFieldToolkit.add_zero] using (limit_add _ _ _ _ (limit_const S) H)
  have Bpolar i : dot vM (v (B i))≤0 := by
    have wz : RealConverges (fun t=>g (σ t) (B i)) 0 := by
      have H := (gL (B i) (bg i)).1
      rw [bz] at H
      exact SL _ _ H
    exact compact_polar_from_relative_scores (fun t=>U (σ t)) (fun t=>P (σ t))
      (fun t=>ZJ (σ t) (B i)) pw (fun t=>g (σ t) (B i)) (fun t=>a (σ t)) K L 0 vM _
      cL wz (by grind only) (fun t=>le_of_lt (compact_weight_positive _ _)) (fun t=>le_of_lt (gpos _ _))
      (SL _ _ al) vL (fun j=>SL _ _ ((gL _ (bg i)).2 j))
      (fun t=>Ucap _ _ (bg i) (Bd i)) (fun t=>Err _ _ (bg i) (Bd i))
  have Borth : dot (v (B 0)) vM=0 := by
    have i0 := Bpolar 0
    have i1 := Bpolar 1
    have E : v (B 1)=(fun j=>(-c)*v (B 0) j) := by funext j;rw [bopp];grind only
    rw [E,dot_scale_right_real] at i1
    rw [dot_comm]
    by_cases H : dot vM (v (B 0))=0
    · exact H
    · have S := AwgnFieldToolkit.mul_pos cp (show 0< -(dot vM (v (B 0))) by grind only)
      grind only
  have Aorth : dot (v (A 0)) vM=0 := by have E:=plane.2;rwa [Rot.dot_preserve] at E
  have Wall i : dot (W0 i) vM=0 := by
    rw [←Rot.dot_preserve,Rbase,dot_comm,basis_dot,plane.1]
  have αp t i : 0<α (σ t) i := by
    have P := bal (σ t) i
    have H := site_profile_ge_one (fun _ : Fin 1=>Z (τ t) (A i)) 0
    change 1≤N (τ t) (A i) at H
    by_cases D : 0<α (σ t) i
    · exact D
    · have W := mul_nonneg (la0 (σ t)) (show 0≤ -(α (σ t) i) by grind only)
      grind only
  refine ⟨τ,τs,r,p,ρ,po,pc,fun t=>h (τ t),fun t=>α (σ t),fun t i=>α0 _ _,fun t=>α1 _,
    fun t=>LA (σ t),fun t=>la0 _,αp,fun t i=>bal _ _,SL _ _ budget,
    fun t=>a (σ t),fun t=>ee (σ t),fun t=>bc (σ t),fun t=>a0 _,SL _ _ al,fun t=>ee0 _,SL _ _ eeL,
    fun t=>bc0 _,SL _ _ bcL,?_,?_,?_,fun t=>Rm (σ t),fun t=>orth _,fun j=>SL _ _ (rl j),L,vM,L0,cL,vL,cmass,Wall,Aorth,Borth⟩
  · intro t i
    have H := coef (σ t) i
    change _≤s (τ t)*bc (σ t)*α (σ t) (ρ i)
    dsimp [bc]
    have E : s (τ t)*(2*(Q*finSum (fun i=>α (σ t) i*N (τ t) (A i)))*LA (σ t))*α (σ t) (ρ i)=
      (s (τ t)*(2*(Q*finSum (fun i=>α (σ t) i*N (τ t) (A i))))*LA (σ t))*α (σ t) (ρ i) := by grind only
    exact E ▸ H
  · exact fun t D dg dis=>⟨Ucap _ _ dg dis,Err _ _ dg dis⟩
  · intro t i dis
    have E := Ax (σ t) i dis
    rw [beq] at E
    exact E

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
