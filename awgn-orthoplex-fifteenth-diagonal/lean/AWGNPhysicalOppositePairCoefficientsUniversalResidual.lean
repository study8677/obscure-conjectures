import AWGNPhysicalOppositePairSetup
import AWGNPhysicalOwnRowsCoefficients

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates finSum finSum_scale coordinates CoordinateIndependent basisVec)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left le_of_lt)

set_option maxHeartbeats 1600000 in
/-- The first own-row opposing-pair balance with uniform physical errors
against all disjoint exterior blocks, without selecting one singleton. -/
theorem physical_opposite_pair_owner_setup_coefficients_universalResidual {m n zdim : Nat}
    (W : Nat→Fin n→Fin (n+zdim)→R) (W0 : Fin n→Fin (n+zdim)→R)
    (hW : ∀ t,CoordinateIndependent (W t)) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (o : Fin n→CentroidBlock m) (A : Fin 2→CentroidBlock m)
    (Z : Nat→CentroidBlock m→Fin (n+zdim)→R) (good : CentroidBlock m→Prop)
    (og : ∀ i,good (o i)) (ag : ∀ i,good (A i))
    (s : Nat→R) (K H Q S G : R) (s0 : ∀ t,0≤s t) (H0 : 0≤H) (Qp : 0<Q) (S0 : 0≤S) (G0 : 0≤G)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+zdim)→R)
    (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D,good D→RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D,good D→∀ j,RealConverges (fun t=>w t D*Z t D j) (v D j))
    (mass : ∀ D,good D→ω D+coordSize (v D)=1)
    (az : ∀ i,ω (A i)=0)
    (opp : dot (v (A 1)) (v (A 0))<0) :
    let N := fun t D=>centroidRawProfile (Z t D)
    (∀ D,good D→RealConverges (fun t=>s t*N t D) 0) →
    (∀ t i j,realAbs (axisDefect (W t) i j)≤(H*(s t*s t))*N t (o i)*N t (o j)) →
    (∀ t D,good D→∀ j,realAbs (dot (Z t D) (W t j))≤(Q*s t)*N t D*N t (o j)) →
    (∀ t,(H*(s t*s t))*finSum (fun i=>N t (o i)*N t (o i))≤1/2) →
    (∀ t i j,o i≠o j→realAbs (axisDefect (W t) i j)≤(G*(s t*s t))*(K-dot (Z t (o i)) (Z t (o j)))) →
    (∀ t i D,good D→o i≠D→realAbs (dot (W t i) (Z t D))≤(S*s t)*(K-dot (Z t (o i)) (Z t D))) →
    (∀ t D E,good D→good E→D≠E→dot (Z t D) (Z t E)≤K) →
    ∃ J : Nat, ∃ r : Nat, ∃ p : Fin r→Fin n,
      ∃ ρ : Fin r→Fin 2, (∀ i,o (p i)=A (ρ i)) ∧ (∀ i,(∃ j,o i=A j)→∃ q,p q=i) ∧
      ∃ h : ∀ t,CoordinateIndependent (fun i=>W t (p i)),
      ∃ α : Nat→Fin 2→R, ∃ LA : Nat→R,
      (∀ t i,0≤α t i) ∧ (∀ t,finSum (α t)=1) ∧ (∀ t,0≤LA t) ∧
      (∀ t i,N (t+J) (A i)≤LA t*α t i) ∧
      RealConverges (fun t=>s (t+J)*s (t+J)*LA t*finSum (fun i=>α t i*N (t+J) (A i))) 0 ∧
      let U := fun t=>coordinates (fun i=>Z (t+J) (A i)) (α t)
      let P := fun t=>orthogonalResidual (fun i=>W (t+J) (p i)) (h (t+J)) (U t)
      let Rm := fun t j=>w (t+J) (A 0)*orthogonalResidual (fun i=>W (t+J) (p i)) (h (t+J)) (Z (t+J) (A 0)) j
      ∃ Rot : FixedOrthogonalMap (n+zdim), ∃ a b aE : Nat→R,
      (∀ t,0≤aE t) ∧ RealConverges aE 0 ∧ (∀ t,b t=s (t+J)*(S+G*aE t)) ∧
      (∀ t i,realAbs (projectionCoefficients (fun j=>W (t+J) (p j)) (h (t+J)) (U t) i)≤
        (s (t+J)*(2*(Q*finSum (fun i=>α t i*N (t+J) (A i))))*LA t)*α t (ρ i)) ∧
      (∀ i,Rot.run (W0 i)=basisVec (Fin.castAdd zdim i)) ∧
      (∀ t,0≤a t) ∧ (∀ t,0≤b t) ∧ RealConverges a 0 ∧
      (∀ t,dot (Rm t) (P t)=0) ∧
      (∀ j,RealConverges (fun t=>Rm t j) (v (A 0) j)) ∧
      (∀ D,good D→∀ i,Rot.run (v D) (Fin.castAdd zdim i)=0) ∧
      (∀ t i,(∃ j,o i=A j)→dot (W (t+J) i) (P t)=0) ∧
      (∀ t D,good D→(∀ j,D≠A j)→dot (U t) (Z (t+J) D)≤K) ∧
      (∀ t D,good D→(∀ j,D≠A j)→
        realAbs (dot (U t) (Z (t+J) D)-dot (P t) (Z (t+J) D))≤a t*(K-dot (U t) (Z (t+J) D))) ∧
      (∀ t i,(∀ j,o i≠A j)→
        realAbs (dot (W (t+J) i) (P t))≤b t*(K-dot (U t) (Z (t+J) (o i)))) ∧
      (∀ D,good D→RealConverges (fun t=>b t/compactSiteWeight (fun _ : Fin 1=>Z (t+J) D) 0) 0) := by
  classical
  intro N shr gc xc sm gs xs cap
  have Q0 := le_of_lt Qp
  obtain ⟨r,p,ρ,po,pc,pi,hE,est⟩ := physical_source_axis_family_coefficients W hW o A Z s good og
    K H Q S G s0 H0 Q0 S0 G0 gc (fun t i=>xc t (A i) (ag i)) sm gs
    (fun t i j=>xs t j (A i) (ag i))
    (fun t i D Dg _=>xs t i D Dg)
    (fun t i D Dg dis=>cap t _ _ (ag i) Dg (Ne.symm (dis i)))
  have shrO i := shr (o i) (og i)
  have gcr t i j : realAbs (axisDefect (W t) i j)≤H*(s t*N t (o i))*(s t*N t (o j)) := by
    have X := gc t i j
    grind only
  have xcr t D (Dg : good D) j : realAbs (dot (Z t D) (W t j))≤Q*(s t*N t (o j))*N t D := by
    have X := xc t D Dg j
    grind only
  let V1 : Nat→Fin 2→Fin (n+zdim)→R := fun t i=>orthogonalResidual (fun j=>W t (p j)) (hE t) (Z t (A i))
  have prMass D (Dg : good D) : RealConverges (fun t=>w t D*N t D) 1 := by
    let array : Nat→Fin 1→Fin (n+zdim)→R := fun t _=>Z t D
    have X := weighted_site_profile_limit array (fun t=>w t D) (ω D) (v D) 0
      (fun t=>w0 t D) (wl D Dg) (vl D Dg)
    rwa [mass D Dg] at X
  have vaL (i : Fin 2) (j : Fin (n+zdim)) : RealConverges (fun t=>w t (A i)*V1 t i j) (v (A i) j) :=
    any_owner_subframe_preserves_normalized_limit W W0 p pi hE WL s (fun t j=>N t (o j))
      (fun t=>Z t (A i)) (fun t=>N t (A i)) (fun t=>w t (A i)) H Q (v (A i)) 1 shrO
      (fun t=>w0 t (A i)) (prMass _ (ag i)) (vl _ (ag i)) gcr (fun t=>xcr t _ (ag i)) j
  have ap : 0<dot (v (A 0)) (v (A 0)) := by
    have m := mass (A 0) (ag 0)
    rw [az,AwgnFieldToolkit.zero_add] at m
    exact centroid_heavy_self_positive _ m
  obtain ⟨J,α,LA,α0,α1,la0,bal,pbal,budget⟩ := normalized_opposite_pair_balance_general
    V1 (fun t i=>w t (A i)) (fun t i=>N t (A i)) s Q
    (fun _ _=>centroid_raw_profile_nonneg _) s0 Q0 (fun i=>v (A i)) (fun _=>1)
    (fun _=>by grind only) ap opp vaL (fun i=>prMass _ (ag i)) (fun i=>shr _ (ag i))
  let sh := fun t=>t+J
  let U := fun t=>coordinates (fun i=>Z (sh t) (A i)) (α t)
  let P := fun t=>orthogonalResidual (fun i=>W (sh t) (p i)) (hE (sh t)) (U t)
  let Rm := fun t j=>w (sh t) (A 0)*V1 (sh t) 0 j
  have P' t : P t=coordinates (V1 (sh t)) (α t) := by
    unfold P U
    rw [weighted_projection_residual_commute]
  have Pbal t : dot (Rm t) (P t)=0 := by rw [dot_comm,P'];exact pbal t
  have tL (g : Nat→R) (a : R) (h : RealConverges g a) : RealConverges (fun t=>g (sh t)) a :=
    convergence_after_common_tail _ _ h J
  let γ : Nat→Fin 2→R := fun t=>α (t-J)
  let la : Nat→R := fun t=>if J≤t then LA (t-J) else finSum (fun i=>N t (A i))*2
  let γ' : Nat→Fin 2→R := fun t i=>if J≤t then γ t i else 1/2
  have γ0 t i : 0≤γ' t i := by unfold γ';split;exact α0 _ _;grind only
  have γ1 t : finSum (γ' t)=1 := by
    by_cases h : J≤t
    · have E : γ' t=α (t-J) := by funext i;simp [γ',γ,h]
      rw [E,α1]
    · have E : γ' t=fun _=>1/2 := by funext i;simp [γ',h]
      rw [E,finSum_const_real]
      grind only
  have la0' t : 0≤la t := by
    unfold la
    split
    · exact la0 _
    · have B := AwgnFieldProjection.finSum_nonneg (fun i=>N t (A i)) (fun i=>centroid_raw_profile_nonneg _)
      exact mul_nonneg B (by grind only)
  have bal' t i : N t (A i)≤la t*γ' t i := by
    by_cases h : J≤t
    · have E : t-J+J=t := by omega
      simpa [la,γ',γ,h,E] using bal (t-J) i
    · have M := finite_sum_entry_le (fun i=>N t (A i)) (fun i=>centroid_raw_profile_nonneg _) i
      simp only [la,γ',h,ite_false]
      grind only
  obtain ⟨ERR,COEFF,AX⟩ := est γ' la la0' γ0 γ1 bal'
  have At t : γ' (sh t)=α t := by
    have I : J≤sh t := by dsimp [sh];omega
    have E : sh t-J=t := by dsimp [sh];omega
    funext i
    simp [γ',γ,I,E]
  have La t : la (sh t)=LA t := by
    have I : J≤sh t := by dsimp [sh];omega
    have E : sh t-J=t := by dsimp [sh];omega
    simp [la,I,E]
  let aa := fun t=>s (sh t)*s (sh t)*(2*(Q*finSum (fun i=>α t i*N (sh t) (A i))))*((n:R)*LA t)
  let a := fun t=>S*aa t
  let b := fun t=>s (sh t)*(S+G*aa t)
  have aaL : RealConverges aa 0 := by
    have H := limit_mul _ _ _ _ (limit_const (n:R)) budget
    rw [AwgnFieldToolkit.mul_zero] at H
    have RE : (fun t=>(n:R)*(2*Q*finSum (fun i=>α t i*N (sh t) (A i))*s (sh t)*s (sh t)*LA t))=aa := by
      funext t
      dsimp [aa]
      grind only
    rwa [RE] at H
  have aL : RealConverges a 0 := by
    have L := limit_mul _ _ _ _ (limit_const S) aaL
    rwa [AwgnFieldToolkit.mul_zero] at L
  have aa0 t : 0≤aa t := by
    have M := AwgnFieldProjection.finSum_nonneg (fun i=>α t i*N (sh t) (A i))
      (fun i=>mul_nonneg (α0 t i) (centroid_raw_profile_nonneg _))
    exact mul_nonneg (mul_nonneg (mul_nonneg (s0 _) (s0 _)) (mul_nonneg (by grind only)
      (mul_nonneg Q0 M))) (mul_nonneg (nat_real_nonnegative n) (la0 t))
  have a0 t : 0≤a t := mul_nonneg S0 (aa0 t)
  have b0 t : 0≤b t := by
    have H := mul_nonneg G0 (aa0 t)
    exact mul_nonneg (s0 _) (by grind only)
  have Err t D (Dg : good D) (dis : ∀ i,D≠A i) :
      realAbs (dot (U t) (Z (sh t) D)-dot (P t) (Z (sh t) D))≤
       a t*(K-dot (U t) (Z (sh t) D)) := by
    have E := ERR (sh t) D Dg dis
    dsimp only at E
    rw [At,La] at E
    exact E
  have Ax t i (dis : ∀ j,o i≠A j) :
      realAbs (dot (W (sh t) i) (P t))≤b t*(K-dot (U t) (Z (sh t) (o i))) := by
    have E := AX (sh t) i dis
    dsimp only at E
    rw [At,La] at E
    exact E
  have own0 t i (hi : ∃ j,o i=A j) : dot (W (sh t) i) (P t)=0 := by
    obtain ⟨j,rfl⟩ := pc i hi
    exact orthogonal_residual_spec (fun i=>W (sh t) (p i)) (hE (sh t)) _ j
  have Ucap t D (Dg : good D) (dis : ∀ j,D≠A j) : dot (U t) (Z (sh t) D)≤K := by
    rw [dot_comm]
    unfold U
    rw [dot_coordinates]
    have X := AwgnFieldProjection.finSum_le
      (fun i=>α t i*dot (Z (sh t) D) (Z (sh t) (A i))) (fun i=>K*α t i) (fun i=>by
        rw [dot_comm]
        have H := mul_le_mul_of_nonneg_left (cap (sh t) _ _ (ag i) Dg (Ne.symm (dis i))) (α0 t i)
        grind only)
    rw [finSum_scale,α1] at X
    grind only
  have Gc i j : RealConverges (fun t=>H*(s t*N t (o i))*(s t*N t (o j))) 0 := by
    have X := limit_mul _ _ _ _ (limit_const H) (shrO i)
    rw [AwgnFieldToolkit.mul_zero] at X
    have Y := limit_mul _ _ _ _ X (shrO j)
    rwa [AwgnFieldToolkit.zero_mul] at Y
  have gd i j : axisDefect W0 i j=0 := by
    apply frame_zero_limit_of_absolute_envelope _ _ _ _ (Gc i j) ⟨0,fun t _=>gcr t i j⟩
    exact limit_sub _ _ _ _ (limit_const (if i=j then (1:R) else 0)) (limit_dot _ _ _ _ (WL i) (WL j))
  have ou i : dot (W0 i) (W0 i)=1 := by
    have H := gd i i
    unfold axisDefect at H
    rw [ite_eq_left rfl] at H
    grind only
  have oo i j (ne : i≠j) : dot (W0 i) (W0 j)=0 := by
    have H := gd i j
    unfold axisDefect at H
    rw [ite_eq_right ne] at H
    grind only
  obtain ⟨Rot,Hrot⟩ := orthonormal_axes_can_be_canonical W0 ou oo
  let rot := Rot.run
  have orthoProfile (X : Nat→Fin (n+zdim)→R) (u M : Nat→R) (z0 : Fin (n+zdim)→R) (c : R)
      (u0 : ∀ t,0≤u t) (L : ∀ j,RealConverges (fun t=>u t*X t j) (z0 j))
      (L' : RealConverges (fun t=>u t*M t) c)
      (C : ∀ t i,realAbs (dot (X t) (W t i))≤Q*(s t*N t (o i))*M t) :
      ∀ i,rot z0 (Fin.castAdd zdim i)=0 := by
    intro i
    have G1 := limit_mul _ _ _ _ (limit_const Q) (shrO i)
    rw [AwgnFieldToolkit.mul_zero] at G1
    have G2 := limit_mul _ _ _ _ G1 L'
    rw [AwgnFieldToolkit.zero_mul] at G2
    have bp t : realAbs (dot (W t i) (fun j=>u t*X t j))≤Q*(s t*N t (o i))*(u t*M t) := by
      rw [dot_scale_right_real,site_abs_mul_nonnegative _ _ (u0 t),dot_comm]
      have T := mul_le_mul_of_nonneg_left (C t i) (u0 t)
      grind only
    have ZZ := frame_zero_limit_of_absolute_envelope _ _ _ (limit_dot _ _ _ _ (WL i) L) G2 ⟨0,fun t _=>bp t⟩
    have E := Rot.dot_preserve (W0 i) z0
    rw [Hrot,dot_comm (AwgnFieldProjection.basisVec _),basis_dot,ZZ] at E
    exact E
  have hV D (Dg : good D) i : rot (v D) (Fin.castAdd zdim i)=0 :=
    orthoProfile (fun t=>Z t D) (fun t=>w t D) (fun t=>N t D) (v D) 1 (fun t=>w0 t D) (vl D Dg)
      (prMass D Dg) (fun t=>xcr t D Dg) i
  have bgt (D : CentroidBlock m) (Dg : good D) :
      RealConverges (fun t=>b t/compactSiteWeight (fun _ : Fin 1=>Z (sh t) D) 0) 0 :=
    own_row_rate_ratio_vanishes (fun t=>s (sh t)) (fun t=>N (sh t) D)
      (fun t=>compactSiteWeight (fun _ : Fin 1=>Z (sh t) D) 0) aa S G
      (fun t=>compact_weight_profile_mass _ _) (fun t=>compact_weight_positive _ _)
      (tL _ _ (shr D Dg)) aaL
  have eqBudget :
      RealConverges (fun t=>s (sh t)*s (sh t)*LA t*finSum (fun i=>α t i*N (sh t) (A i))) 0 := by
    have rb t : (2*Q)*(s (sh t)*s (sh t)*LA t*finSum (fun i=>α t i*N (sh t) (A i)))=
      2*Q*finSum (fun i=>α t i*N (sh t) (A i))*s (sh t)*s (sh t)*LA t := by grind only
    have L : RealConverges (fun t=>(2*Q)*(s (sh t)*s (sh t)*LA t*finSum (fun i=>α t i*N (sh t) (A i)))) 0 := by
      have e := funext rb
      rwa [e]
    have LP := recovery_limit_when_weight_positive _ _ _ _
      (show 0<(2:R)*Q from AwgnFieldToolkit.mul_pos (by grind only) Qp) (limit_const ((2:R)*Q)) L
    rw [show (0:R)/(2*Q)=0 by grind only] at LP
    exact LP
  have cb t i : realAbs (projectionCoefficients (fun j=>W (sh t) (p j)) (hE (sh t)) (U t) i)≤
      (s (sh t)*(2*(Q*finSum (fun i=>α t i*N (sh t) (A i))))*LA t)*α t (ρ i) := by
    have E := COEFF (sh t) i
    dsimp only at E
    rw [At,po] at E
    have N0 := AwgnFieldProjection.finSum_nonneg (fun i=>α t i*N (sh t) (A i))
      (fun i=>mul_nonneg (α0 t i) (centroid_raw_profile_nonneg _))
    have M := mul_nonneg (s0 (sh t)) (mul_nonneg (show (0:R)≤2 by grind only) (mul_nonneg Q0 N0))
    have F := mul_le_mul_of_nonneg_left (bal t (ρ i)) M
    exact AwgnFieldToolkit.le_trans E (by grind only)
  exact ⟨J,r,p,ρ,po,pc,hE,α,LA,α0,α1,la0,bal,eqBudget,
    Rot,a,b,aa,aa0,aaL,fun _=>rfl,cb,Hrot,a0,b0,aL,Pbal,fun j=>tL _ _ (vaL 0 j),hV,own0,Ucap,Err,Ax,bgt⟩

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
