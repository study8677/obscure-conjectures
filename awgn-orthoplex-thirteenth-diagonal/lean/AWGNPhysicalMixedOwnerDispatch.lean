import AWGNRestrictedFrameProfile
import AWGNFixedOrthogonalInverse
import AWGNRescaledOpposingDeficit
import AWGNCanonicalInverseProfileTransfer
import AWGNSingletonMixedEnergyLift
import AWGNOppositePairGeneralBalance
import AWGNPositiveBalancePolar

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates finSum finSum_scale coordinates CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left le_of_lt)
open AwgnBisection (StrictSteps)

def MixedOpposingOwnerResidual {m n k : Nat}
    (W : Nat→Fin n→Fin (n+3)→R) (Z : Nat→CentroidBlock m→Fin (n+3)→R)
    (o : Fin n→CentroidBlock m) (A : Fin 2→CentroidBlock m) (B : CentroidBlock m) (K : R) (s : Nat→R)
    (q : Fin (n+3)→R) (z : Fin k→Fin (n+3)→R) (τ : Nat→Nat) : Prop :=
  ∃ r : Nat,∃ p : Fin r→Fin n,
    (∀ i,∃ j,o (p i)=A j) ∧ (∀ i,(∃ j,o i=A j)→∃ j,p j=i) ∧
    ∃ h : ∀ t,CoordinateIndependent (fun i=>W (τ t) (p i)),∃ α : Nat→Fin 2→R,
      (∀ t i,0≤α t i) ∧ (∀ t,finSum (α t)=1) ∧
      let U := fun t=>coordinates (fun i=>Z (τ t) (A i)) (α t)
      let P := fun t=>orthogonalResidual (fun i=>W (τ t) (p i)) (h t) (U t)
      ∃ LA : Nat→R,(∀ t,0≤LA t) ∧ (∀ t i,centroidRawProfile (Z (τ t) (A i))≤LA t*α t i) ∧
      RealConverges (fun t=>s (τ t)*s (τ t)*LA t*finSum (fun i=>α t i*centroidRawProfile (Z (τ t) (A i)))) 0 ∧
      (∃ N,∀ t,N≤t→dot (orthogonalResidual (fun i=>W (τ t) (p i)) (h t) (Z (τ t) (A 0))) (P t)=0) ∧
      ∃ u : Nat→R,(∀ t,0<u t) ∧
      let uB := fun t=>compactSiteWeight (fun _ : Fin 1=>Z (τ t) B) 0
      (∃ c:R,0<c ∧ (∀ j,RealConverges (fun t=>u t*P t j) (-(c*q j))) ∧
        RealConverges (fun t=>u t*uB t*(K-dot (U t) (Z (τ t) B))) (c*dot q q)) ∧
      RealConverges u 0 ∧
      (∀ i,dot q (z i)=0) ∧
      (∃ x : Fin k→R,(∀ i j,dot (z i) (z j)=x i*x j) ∧ ∃ i j,x i*x j<0)

set_option maxHeartbeats 2800000 in
theorem physical_mixed_owner_dispatch {m n k : Nat}
    (W : Nat→Fin n→Fin (n+3)→R) (W0 : Fin n→Fin (n+3)→R)
    (hW : ∀ t,CoordinateIndependent (W t)) (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (o : Fin n→CentroidBlock m) (A : Fin 2→CentroidBlock m) (B : CentroidBlock m) (F : Fin k→CentroidBlock m)
    (Z : Nat→CentroidBlock m→Fin (n+3)→R) (good : CentroidBlock m→Prop)
    (og : ∀ i,good (o i)) (ag : ∀ i,good (A i)) (bg : good B) (fg : ∀ i,good (F i))
    (Bd : ∀ i,B≠A i) (Fd : ∀ j i,F j≠A i) (FB : ∀ i,F i≠B)
    (s : Nat→R) (K H Q S G : R) (s0 : ∀ t,0≤s t) (H0 : 0≤H) (Qp : 0<Q) (S0 : 0≤S) (G0 : 0≤G)
    (w : Nat→CentroidBlock m→R) (ω : CentroidBlock m→R) (v : CentroidBlock m→Fin (n+3)→R)
    (w0 : ∀ t D,0≤w t D)
    (wl : ∀ D,good D→RealConverges (fun t=>w t D) (ω D))
    (vl : ∀ D,good D→∀ j,RealConverges (fun t=>w t D*Z t D j) (v D j))
    (mass : ∀ D,good D→ω D+coordSize (v D)=1)
    (az : ∀ i,ω (A i)=0) (bz : ω B=0)
    (opp : dot (v (A 1)) (v (A 0))<0)
    (rel : ∃ x y:R,0<x ∧ 0<y ∧ ∀ j,x*v (A 0) j+y*v (A 1) j=0)
    (f : Fin k→Fin (n+3)→R) (fl : ∀ i j,RealConverges (fun t=>Z t (F i) j) (f i j)) :
    let N := fun t D=>centroidRawProfile (Z t D)
    (∀ D,good D→RealConverges (fun t=>s t*N t D) 0) →
    (∀ t i j,realAbs (axisDefect (W t) i j)≤(H*(s t*s t))*N t (o i)*N t (o j)) →
    (∀ t D,good D→∀ j,realAbs (dot (Z t D) (W t j))≤(Q*s t)*N t D*N t (o j)) →
    (∀ t,(H*(s t*s t))*finSum (fun i=>N t (o i)*N t (o i))≤1/2) →
    (∀ t i j,o i≠o j→realAbs (axisDefect (W t) i j)≤(G*(s t*s t))*(K-dot (Z t (o i)) (Z t (o j)))) →
    (∀ t i D,good D→o i≠D→realAbs (dot (W t i) (Z t D))≤(S*s t)*(K-dot (Z t (o i)) (Z t D))) →
    (∀ t D E,good D→good E→D≠E→dot (Z t D) (Z t E)≤K) →
    ∃ τ : Nat→Nat,StrictSteps τ ∧
      ((∃ α : Nat→Fin 2→R,(∀ t i,0≤α t i) ∧ (∀ t,finSum (α t)=1) ∧
         MixedMacroLimitEdges (fun t=>coordinates (fun i=>Z (τ t) (A i)) (α t)) (fun t j=>Z (τ t) (F j))) ∨
       MixedOpposingOwnerResidual W Z o A B K s (v B) f τ) := by
  classical
  intro N shr gc xc sm gs xs cap
  have Q0 := le_of_lt Qp
  obtain ⟨r,p,ρ,po,pc,pi,hE,est⟩ := physical_source_axis_family_and_estimate W hW o A Z s good og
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
  let V1 : Nat→Fin 2→Fin (n+3)→R := fun t i=>orthogonalResidual (fun j=>W t (p j)) (hE t) (Z t (A i))
  have prMass D (Dg : good D) : RealConverges (fun t=>w t D*N t D) 1 := by
    let array : Nat→Fin 1→Fin (n+3)→R := fun t _=>Z t D
    have X := weighted_site_profile_limit array (fun t=>w t D) (ω D) (v D) 0
      (fun t=>w0 t D) (wl D Dg) (vl D Dg)
    rwa [mass D Dg] at X
  have vaL (i : Fin 2) (j : Fin (n+3)) : RealConverges (fun t=>w t (A i)*V1 t i j) (v (A i) j) :=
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
  obtain ⟨ERR,AX⟩ := est γ' la la0' γ0 γ1 bal'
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
  have orthoProfile (X : Nat→Fin (n+3)→R) (u M : Nat→R) (z0 : Fin (n+3)→R) (c : R)
      (u0 : ∀ t,0≤u t) (L : ∀ j,RealConverges (fun t=>u t*X t j) (z0 j))
      (L' : RealConverges (fun t=>u t*M t) c)
      (C : ∀ t i,realAbs (dot (X t) (W t i))≤Q*(s t*N t (o i))*M t) :
      ∀ i,rot z0 (Fin.castAdd 3 i)=0 := by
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
  have hV D (Dg : good D) i : rot (v D) (Fin.castAdd 3 i)=0 :=
    orthoProfile (fun t=>Z t D) (fun t=>w t D) (fun t=>N t D) (v D) 1 (fun t=>w0 t D) (vl D Dg)
      (prMass D Dg) (fun t=>xcr t D Dg) i
  have hF j i : rot (f j) (Fin.castAdd 3 i)=0 := by
    have L : RealConverges (fun t=>N t (F j)) (1+coordSize (f j)) :=
      limit_add _ _ _ _ (limit_const 1) (coord_size_general_limit _ _ (fl j))
    have M := orthoProfile (fun t=>Z t (F j)) (fun _=>1) (fun t=>N t (F j)) (f j) (1+coordSize (f j))
      (fun _=>by grind only) (fun y=>by simpa only [Lean.Grind.Semiring.one_mul] using fl j y)
      (by simpa only [Lean.Grind.Semiring.one_mul] using L) (fun t=>xcr t _ (fg j)) i
    exact M
  have crossLimit (A B : CentroidBlock m) (Ag : good A) (Bg : good B) (AB : A≠B)
      (wa wb : Nat→R) (l r : R) (vA vB : Fin (n+3)→R)
      (wa0 : ∀ t,0≤wa t) (wb0 : ∀ t,0≤wb t)
      (waL : RealConverges wa l) (wbL : RealConverges wb r) (lr : l*r=0)
      (A_L : ∀ j,RealConverges (fun t=>wa t*Z t A j) (vA j))
      (B_L : ∀ j,RealConverges (fun t=>wb t*Z t B j) (vB j)) : dot vA vB≤0 := by
    have C := limit_mul _ _ _ _ waL wbL
    rw [lr] at C
    have E := limit_mul _ _ _ _ C (limit_const K)
    rw [AwgnFieldToolkit.zero_mul] at E
    apply limit_preserves_le _ _ _ _ (limit_dot _ _ _ _ A_L B_L) E
    refine ⟨0,fun t _=>?_⟩
    rw [dot_scale_left_real,dot_scale_right_real]
    have E := mul_le_mul_of_nonneg_left (cap t _ _ Ag Bg AB) (mul_nonneg (wa0 t) (wb0 t))
    grind only
  have heavyF (D : CentroidBlock m) (Dg : good D) (Dz : ω D=0)
      (i : Fin k) (ne : D≠F i) : dot (v D) (f i)≤0 := by
    apply crossLimit D (F i) Dg (fg i) ne (fun t=>w t D) (fun _=>1) 0 1 (v D) (f i)
      (fun t=>w0 t D) (fun _=>by grind only) (by rw [←Dz];exact wl D Dg) (limit_const 1)
      (by grind only) (vl D Dg)
    intro j
    simpa only [Lean.Grind.Semiring.one_mul] using fl i j
  have qf i : dot (v B) (f i)≤0 := heavyF B bg bz i (Ne.symm (FB i))
  have pqB i : dot (v (A i)) (v B)≤0 :=
    crossLimit (A i) B (ag i) bg (Ne.symm (Bd i)) (fun t=>w t (A i)) (fun t=>w t B) 0 0 _ _
      (fun t=>w0 t _) (fun t=>w0 t _) (by rw [←az];exact wl _ (ag i)) (by rw [←bz];exact wl _ bg)
      (by grind only) (vl _ (ag i)) (vl _ bg)
  have posPair (Y : Fin (n+3)→R) (a : ∀ i,dot (v (A i)) Y≤0) : dot (v (A 0)) Y=0 := by
    obtain ⟨x,y,xp,yp,rel⟩ := rel
    have eq : (fun j=>x*v (A 0) j+y*v (A 1) j)=(fun _=>0) := funext rel
    have P := congrArg (fun v=>dot Y v) eq
    rw [AwgnFieldProjection.dot_add_right,dot_scale_right_real,dot_scale_right_real,
      dot_comm Y (v (A 0)),dot_comm Y (v (A 1)),AwgnFieldProjection.dot_zero_right] at P
    have P0 := a 0
    have P1 := a 1
    by_cases E : dot (v (A 0)) Y=0
    · exact E
    · have C := AwgnFieldToolkit.mul_pos xp (show 0< -(dot (v (A 0)) Y) by grind only)
      have D := mul_nonneg (le_of_lt yp) (show 0≤ -(dot (v (A 1)) Y) by grind only)
      grind only
  have sch : dot (v (A 0)) (v B)=0 := posPair _ pqB
  have fch j : dot (v (A 0)) (f j)=0 := posPair _ (fun i=>heavyF _ (ag i) (az i) j (Ne.symm (Fd j i)))
  have bpos : 0<dot (v B) (v B) := by
    have M := mass B bg
    rw [bz,AwgnFieldToolkit.zero_add] at M
    exact centroid_heavy_self_positive _ M
  let g : Nat→CentroidBlock m→R := fun t D=>compactSiteWeight (fun _ : Fin 1=>Z t D) 0
  have gi t D : 0<g t D := compact_weight_positive _ _
  have gN t D : g t D*N t D=1 := compact_weight_profile_mass _ _
  have gl D (Dg : good D) : RealConverges (fun t=>g t D) (ω D) ∧
      ∀ j,RealConverges (fun t=>g t D*Z t D j) (v D j) :=
    inverse_profile_preserves_limits (fun t (_ : Fin 1)=>Z t D) (fun t=>w t D) 0 _ _
      (fun t=>w0 t D) (wl D Dg) (vl D Dg) (mass D Dg)
  have vecL (X : Nat→Fin (n+3)→R) (u : Nat→R) (z : Fin (n+3)→R)
      (h : ∀ j,RealConverges (fun t=>u t*X t j) (z j)) (j : Fin (n+3)) :
      RealConverges (fun t=>u t*rot (X t) j) (rot z j) := by
    have H := Rot.preserves_limits _ _ h j
    have Q : (fun t=>rot (fun l=>u t*X t l) j)=(fun t=>u t*rot (X t) j) := by
      funext t
      unfold rot
      rw [fixed_orthogonal_map_scale]
    rwa [Q] at H
  have extRate (D : CentroidBlock m) (Dg : good D) : RealConverges (fun t=>b t/g (sh t) D) 0 :=
    own_row_rate_ratio_vanishes (fun t=>s (sh t)) (fun t=>N (sh t) D) (fun t=>g (sh t) D) aa S G
      (fun t=>gN (sh t) D) (fun t=>gi (sh t) D) (tL _ _ (shr D Dg)) aaL
  obtain ⟨σ,hσ,decision⟩ := mixed_source_projection_compact_dispatch
    (fun t=>rot (U t)) (fun t=>rot (P t)) (fun t=>rot (Z (sh t) B)) (fun t=>rot (Rm t))
    (fun t i=>rot (Z (sh t) (F i))) (fun t i=>rot (W (sh t) i)) (fun t i=>rot (Z (sh t) (o i)))
    b (fun t=>g (sh t) B) a (fun t i=>g (sh t) (o i)) K
    (rot (v (A 0))) (rot (v B)) (fun i=>rot (f i)) (fun i=>rot (v (o i))) (fun i=>ω (o i))
    (fun i=>∃ j,o i=A j) aL b0 a0
    (fun i j=>by have H := Rot.preserves_limits _ _ (fun j=>tL _ _ (WL i j)) j; rwa [Hrot] at H)
    (fun t i h=>by unfold rot;rw [Rot.dot_preserve];exact own0 t i h)
    (fun t i _=>gi _ _) (fun i _=>tL _ _ (gl _ (og i)).1) (fun i _=>extRate _ (og i))
    (fun i _ j=>vecL _ _ _ (fun J=>tL _ _ ((gl _ (og i)).2 J)) j)
    (fun t i h=>by unfold rot;rw [Rot.dot_preserve];exact Ucap _ _ (og i) (fun j=>fun E=>h ⟨j,E⟩))
    (fun t i h=>by unfold rot;rw [Rot.dot_preserve,Rot.dot_preserve];exact Err _ _ (og i) (fun j=>fun E=>h ⟨j,E⟩))
    (fun t i h=>by unfold rot;rw [Rot.dot_preserve,Rot.dot_preserve];exact Ax _ _ (fun j=>fun E=>h ⟨j,E⟩))
    (fun j=>Rot.preserves_limits _ _ (fun j=>tL _ _ (vaL 0 j)) j)
    (fun t=>by unfold rot;rw [Rot.dot_preserve];exact Pbal t)
    (by rw [←bz];exact tL _ _ (gl _ bg).1)
    (fun t=>le_of_lt (gi _ _))
    (fun j=>vecL _ _ _ (fun l=>tL _ _ ((gl _ bg).2 l)) j)
    (fun i j=>Rot.preserves_limits _ _ (fun l=>tL _ _ (fl i l)) j)
    (hV _ (ag 0)) (by unfold rot;rw [Rot.dot_preserve];exact ap)
    ⟨hV _ bg,by unfold rot;rw [Rot.dot_preserve];exact sch⟩ (by unfold rot;rw [Rot.dot_preserve];exact bpos)
    (fun i=>⟨hF i,by unfold rot;rw [Rot.dot_preserve];exact fch i⟩)
    (fun i=>by unfold rot;rw [Rot.dot_preserve];exact qf i)
    (fun t=>by unfold rot;rw [Rot.dot_preserve];exact Ucap t _ bg Bd)
    (fun t i=>by unfold rot;rw [Rot.dot_preserve];exact Ucap t _ (fg i) (Fd i))
    (fun t=>by unfold rot;rw [Rot.dot_preserve,Rot.dot_preserve];exact Err t _ bg Bd)
    (fun t i=>by unfold rot;rw [Rot.dot_preserve,Rot.dot_preserve];exact Err t _ (fg i) (Fd i))
  let τ := fun t=>sh (σ t)
  have strict : StrictSteps τ := by
    intro t
    have H:=hσ t
    dsimp [τ,sh]
    omega
  refine ⟨τ,strict,?_⟩
  rcases decision with Ed|⟨c,cp,rv,rz,q0,x,xp,xx⟩
  · left
    refine ⟨fun t=>α (σ t),fun t=>α0 (σ t),fun t=>α1 (σ t),?_⟩
    obtain ⟨E,C,D,I,V,Vlim,sc⟩ := Ed
    refine ⟨E,C,D,I,V,?_,sc⟩
    intro e ok
    have H := Vlim e ok
    have M t (i : Fin (k+1)) :
        Fin.cases (rot (U (σ t))) (fun j=>rot (Z (τ t) (F j))) i=
          rot (Fin.cases (U (σ t)) (fun j=>Z (τ t) (F j)) i) := Fin.cases rfl (fun _=>rfl) i
    have J : (fun t=>dot (Fin.cases (rot (U (σ t))) (fun j=>rot (Z (τ t) (F j))) e.1)
          (Fin.cases (rot (U (σ t))) (fun j=>rot (Z (τ t) (F j))) e.2))=
        (fun t=>dot (Fin.cases (U (σ t)) (fun j=>Z (τ t) (F j)) e.1)
          (Fin.cases (U (σ t)) (fun j=>Z (τ t) (F j)) e.2)) := by
      funext t
      rw [M,M]
      exact Rot.dot_preserve _ _
    rwa [J] at H
  · right
    let u := fun t=>compactSiteWeight (fun _ : Fin 1=>rot (P (σ t))) 0
    have rv0 j : RealConverges (fun t=>u t*P (σ t) j) (-(c*v B j)) := by
      let Xt := fun t l=>u t*rot (P (σ t)) l
      let zt := fun l=> -(c*rot (v B) l)
      have L := fixed_orthogonal_pull_limits Rot Xt zt rv j
      have T : (fun t=>fixedOrthogonalPull Rot (Xt t) j)=(fun t=>u t*P (σ t) j) := by
        funext t
        unfold Xt rot
        rw [←fixed_orthogonal_map_scale,fixed_orthogonal_pull_run]
      have E : fixedOrthogonalPull Rot zt j= -(c*v B j) := by
        have RE : zt=Rot.run (fun j=> -(c*v B j)) := by
          have a : (fun j=> -(c*v B j))=(fun j=>(-c)*v B j) := by funext j;grind only
          rw [a,fixed_orthogonal_map_scale]
          funext j
          dsimp [zt,rot]
          grind only
        rw [RE,fixed_orthogonal_pull_run]
      rwa [T,E] at L
    have subL (g : Nat→R) (l : R) (h : RealConverges g l) : RealConverges (fun t=>g (σ t)) l :=
      limit_along_strict_steps _ _ h σ hσ
    have GB := (gl B bg).1
    rw [bz] at GB
    have DL : RealConverges (fun t=>u t*g (τ t) B*(K-dot (U (σ t)) (Z (τ t) B))) (c*dot (v B) (v B)) :=
      opposing_macro_deficit_product_limit (fun t=>U (σ t)) (fun t=>P (σ t)) (fun t=>Z (τ t) B)
        u (fun t=>g (τ t) B) (fun t=>a (σ t)) K c (v B) rz
        (subL _ _ (tL _ _ GB))
        (fun t=>le_of_lt (compact_weight_positive _ _)) (fun t=>le_of_lt (gi _ _))
        (subL _ _ aL) (fun t=>a0 (σ t)) rv0 (fun j=>subL _ _ (tL _ _ ((gl _ bg).2 j)))
        (fun t=>Ucap (σ t) _ bg Bd) (fun t=>Err (σ t) _ bg Bd)
    have ownBal : ∃ N,∀ t,N≤t→dot (V1 (τ t) 0) (P (σ t))=0 := by
      obtain ⟨Nb,Hb⟩ := (subL _ _ (tL _ _ (prMass _ (ag 0)))) (1/2) (by grind only)
      refine ⟨Nb,fun t ht=>?_⟩
      have H := (Hb t ht).2
      have L : 0<w (τ t) (A 0) := by
        have W := w0 (τ t) (A 0)
        by_cases Alt : 0<w (τ t) (A 0)
        · exact Alt
        · have EE : w (τ t) (A 0)=0 := by grind only
          change (1:R)-w (τ t) (A 0)*N (τ t) (A 0)<1/2 at H
          rw [EE,AwgnFieldToolkit.zero_mul] at H
          grind only
      have B := Pbal (σ t)
      unfold Rm at B
      rw [dot_scale_left_real] at B
      by_cases C : dot (V1 (τ t) 0) (P (σ t))=0
      · exact C
      · by_cases D : 0<dot (V1 (τ t) 0) (P (σ t))
        · have K := AwgnFieldToolkit.mul_pos L D
          grind only
        · have K := AwgnFieldToolkit.mul_pos L (show 0< -(dot (V1 (τ t) 0) (P (σ t))) by grind only)
          grind only
    have oldSmall : RealConverges (fun t=>s (sh t)*s (sh t)*LA t*finSum (fun i=>α t i*N (sh t) (A i))) 0 := by
      have pos : 0<2*Q := AwgnFieldToolkit.mul_pos (by grind only) Qp
      have E : (fun t=>2*Q*(s (sh t)*s (sh t)*LA t*finSum (fun i=>α t i*N (sh t) (A i))))=
          (fun t=>2*Q*finSum (fun i=>α t i*N (sh t) (A i))*s (sh t)*s (sh t)*LA t) := by
        funext t;grind only
      have L := recovery_limit_when_weight_positive (fun _=>2*Q) _ _ 0 pos (limit_const _) (by rwa [E])
      rwa [show (0:R)/(2*Q)=0 by grind only] at L
    refine ⟨r,p,fun i=>⟨ρ i,po i⟩,pc,fun t=>hE (τ t),fun t=>α (σ t),fun t=>α0 (σ t),
      fun t=>α1 (σ t),fun t=>LA (σ t),fun t=>la0 (σ t),fun t=>bal (σ t),subL _ _ oldSmall,ownBal,
      u,fun t=>compact_weight_positive _ _,⟨c,cp,rv0,DL⟩,rz,?_,x,?_,xx⟩
    · intro i
      have X := q0 i
      unfold rot at X
      rwa [Rot.dot_preserve] at X
    · intro i j
      have X := xp i j
      unfold rot at X
      rwa [Rot.dot_preserve] at X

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
