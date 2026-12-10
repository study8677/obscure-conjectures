import AWGNOwnedClippedCorrectionLimits
import AWGNOwnedFourRayBothSides
import AWGNGeneralDegenerateClippedReceivers

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm finSum finSum_scale finSum_nonneg coordinates CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

set_option maxHeartbeats 1800000 in
theorem owned_degenerate_clipped_finite_receiver {m n d : Nat}
    (W : Nat→Fin n→Fin d→R) (hW : ∀ t,CoordinateIndependent (W t))
    (o : Fin n→CentroidBlock m) (Z : Nat→CentroidBlock m→Fin d→R)
    (A : Fin 2→CentroidBlock m) (B F : CentroidBlock m)
    (ab : ∀ i,A i≠B) (af : ∀ i,A i≠F) (bf : B≠F)
    (ok : CentroidBlock m→Prop) (am : ∀ i,ok (A i)) (bm : ok B) (fm : ok F)
    (α : Nat→Fin 2→R) (α0 : ∀ t i,0≤α t i) (α1 : ∀ t,finSum (α t)=1)
    (LA s ρ w : Nat→R) (K S G H Q M c : R)
    (s0 : ∀ t,0≤s t) (sl : RealConverges s 0)
    (K0 : 0≤K) (S0 : 0≤S) (G0 : 0≤G) (H0 : 0≤H) (Q0 : 0≤Q)
    (M0 : 0≤M) (c0 : 0≤c) (la0 : ∀ t,0≤LA t) (ql : Q≤(2*(K+1))*S)
    (wb0 : ∀ t,0<w t) (wbL : RealConverges w 0)
    (vB vF : Fin d→R) (nb : 0<dot vB vB) (nf : R) :
    let N := fun t C=>centroidRawProfile (Z t C)
    let U := fun t=>coordinates (fun i=>Z t (A i)) (α t)
    let V := fun t=>Z t B
    let p := fun t=>2*(Q*finSum (fun i=>α t i*N t (A i)))
    let ar := fun t=>orthogonalResidual (W t) (hW t) (U t)
    let br := fun t=>orthogonalResidual (W t) (hW t) (V t)
    let θ := fun t=>clippedRayLeft (ρ t)
    let γ := fun t=>clippedRayRight (ρ t)
    (∀ i,RealConverges (fun t=>s t*N t (A i)) 0) →
    RealConverges (fun t=>s t*N t B) 0 →
    (∀ i,RealConverges (fun t=>s t*N t (o i)) 0) →
    RealConverges (fun t=>p t*s t*s t*LA t) 0 →
    (∀ t i,N t (A i)≤LA t*α t i) →
    (∀ t j,(∀ i,o j≠A i)→o j≠B→N t (o j)≤M) →
    (∀ t i,dot (Z t (A i)) (Z t B)≤K) →
    (∀ t i,dot (Z t (A i)) (Z t F)≤K) →
    (∀ t,dot (V t) (Z t F)≤K) →
    (∀ t i j,o i≠o j→realAbs (axisDefect (W t) i j)≤(G*(s t*s t))*(K-dot (Z t (o i)) (Z t (o j)))) →
    (∀ t j Z',ok Z'→o j≠Z'→realAbs (dot (W t j) (Z t Z'))≤(S*s t)*(K-dot (Z t (o j)) (Z t Z'))) →
    (∀ t i j,realAbs (axisDefect (W t) i j)≤(H*(s t*s t))*N t (o i)*N t (o j)) →
    (∀ t j Z',ok Z'→realAbs (dot (Z t Z') (W t j))≤(Q*s t)*N t Z'*N t (o j)) →
    (∀ t,(H*(s t*s t))*finSum (fun j=>N t (o j)*N t (o j))≤1/2) →
    (∀ t j,ar t j=ρ t*br t j) →
    (∀ t,realAbs (ρ t)*(2*Q*N t B)≤c*p t) →
    (∀ j,RealConverges (fun t=>w t*br t j) (vB j)) →
    (∀ j,RealConverges (fun t=>orthogonalResidual (W t) (hW t) (Z t F) j) (vF j)) →
    RealConverges (fun t=>N t F) nf →
    RealConverges (fun t=>dot (vectorMix (U t) (V t) (θ t) (γ t)) (Z t F)) 0 := by
  intro N U V p ar br θ γ sa sb so la bal free capAB capAF capBF sg sm cg cm small line ratio bL fL nL
  let L : R := 2*(K+1)
  let D := fun t=>K-dot (V t) (Z t F)
  let X := fun t=>vectorMix (U t) (V t) (θ t) (γ t)
  let Cb := fun t=>dot (U t) (V t)
  let qb := fun t=>Q*N t B
  let Hx := fun t=>dot (br t) (br t)
  let Y := fun t=>fun j=>w t*br t j
  have N0 t i : 0≤N t i := centroid_raw_profile_nonneg _
  have aθ t : 0≤θ t := AwgnFieldToolkit.le_of_lt (clipped_ray_weights (ρ t)).1
  have aγ t : 0≤γ t := (clipped_ray_weights (ρ t)).2.2.1
  have sγ t : θ t+γ t=1 := (clipped_ray_weights (ρ t)).2.2.2.1
  have bθ t : θ t≤1 := by have A:=aγ t;have B:=sγ t;grind only
  have L0 : 0≤L := by dsimp [L];grind only
  have p0 t : 0≤p t := mul_nonneg (by grind)
    (mul_nonneg Q0 (owner_average_profile_nonnegative _ _ (fun i=>N0 t (A i)) (α0 t)))
  have pL : RealConverges (fun t=>p t*s t) 0 := by
    have l := owner_average_profile_scaled_small (fun t i=>N t (A i)) α s (fun t i=>N0 t _) α0 s0 α1 sa
    have V := limit_mul _ _ _ _ (limit_const (2*Q)) l
    rw [AwgnFieldToolkit.mul_zero] at V
    have A : (fun t=>2*Q*(s t*finSum (fun i=>α t i*N t (A i))))=(fun t=>p t*s t) := by
      funext t;dsimp [p];grind only
    rwa [A] at V
  let aa := fun t=>s t*s t*p t*((n:R)*LA t)
  let bb := fun t=>s t*s t*qb t*((n:R)*N t B)
  let rr := fun t=>H*(s t*s t)*((n:R)*finSum (fun i=>N t (o i)*N t (o i)))
  let ff := fun t=>s t*s t*p t*qb t*((n:R)*(M*M))
  let a := fun t=>S*aa t+2*bb t*(S+G*aa t)
  let b := fun t=>ff t*(1+2*rr t)
  have aL' : RealConverges aa 0 := by
    have P := limit_mul _ _ _ _ (limit_const (n:R)) la
    rw [AwgnFieldToolkit.mul_zero] at P
    have E : (fun t=>(n:R)*(p t*s t*s t*LA t))=aa := by funext t;dsimp [aa];grind only
    rwa [E] at P
  have bL' : RealConverges bb 0 := by
    have P := limit_mul _ _ _ _ (limit_const ((n:R)*Q)) (limit_mul _ _ _ _ sb sb)
    have E : (fun t=>(n:R)*Q*((s t*N t B)*(s t*N t B)))=bb := by funext t;dsimp [bb,qb];grind only
    simpa only [E,AwgnFieldToolkit.mul_zero] using P
  have rL' : RealConverges rr 0 := by
    have P := limit_finSum (fun t i=>(s t*N t (o i))*(s t*N t (o i))) (fun _=>(0:R)*0)
      (fun i=>limit_mul _ _ _ _ (so i) (so i))
    simp only [AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero] at P
    have J := limit_mul _ _ _ _ (limit_const (H*(n:R))) P
    rw [AwgnFieldToolkit.mul_zero] at J
    have E : (fun t=>(H*(n:R))*finSum (fun i=>(s t*N t (o i))*(s t*N t (o i))))=rr := by
      funext t
      have F : (fun i=>(s t*N t (o i))*(s t*N t (o i)))=(fun i=>(s t*s t)*(N t (o i)*N t (o i))) := by
        funext i;grind only
      rw [F,AwgnFieldProjection.finSum_scale]
      dsimp [rr];grind only
    rwa [E] at J
  have fL' : RealConverges ff 0 := by
    have P := limit_mul _ _ _ _ (limit_const (Q*((n:R)*(M*M)))) (limit_mul _ _ _ _ pL sb)
    have E : (fun t=>Q*((n:R)*(M*M))*((p t*s t)*(s t*N t B)))=ff := by funext t;dsimp [ff,qb];grind only
    simpa only [E,AwgnFieldToolkit.mul_zero] using P
  obtain ⟨al,bl⟩ := owned_projection_limit_envelope aa bb rr ff S G aL' bL' rL' fL'
  have upper t : Cb t≤K := by
    dsimp [Cb,U,V]
    rw [dot_comm,AwgnFieldProjection.dot_coordinates]
    have F := AwgnFieldProjection.finSum_le
      (fun i=>α t i*dot (Z t B) (Z t (A i))) (fun i=>K*α t i)
      (fun i=>by rw [dot_comm];have P:=mul_le_mul_of_nonneg_left (capAB t i) (α0 t i);grind only)
    rw [finSum_scale,α1] at F
    grind only
  have err t : realAbs (Cb t-dot (ar t) (br t))≤a t*(K-Cb t)+b t := by
    have cc := physical_owned_group_and_receiver_budget (W t) (hW t) o (Z t) A (fun _ : Fin 1=>B) (fun i _=>ab i)
      (α t) (fun _=>1) 0 (LA t) (N t B) M K (s t) S G H Q (s0 t) S0 G0 H0 Q0 (la0 t) (N0 t B) M0
      (α0 t) (α1 t) (fun _=>by grind) (by simp only [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero])
      (bal t) (fun _=>by grind only) (fun j ja jb=>free t j ja (jb 0)) (fun i _=>capAB t i)
      (sg t) (fun i j=>sm t j _ (am i)) (fun i _=>sm t i B bm) (cg t)
      (fun i j=>cm t j _ (am i)) (fun _ j=>cm t j B bm) (small t)
    have e : coordinates (fun _ : Fin 1=>Z t B) (fun _=>1)=Z t B := by
      funext j
      unfold coordinates
      simp only [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero,Lean.Grind.Semiring.one_mul]
    have vv := cc.1
    rw [e] at vv
    simpa only [a,b,aa,bb,rr,ff,Cb,ar,br,U,V,p,qb,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
      AwgnFieldToolkit.add_zero,Lean.Grind.Semiring.one_mul] using vv
  have b0 t : 0≤b t := by
    have X := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (s0 t) (s0 t)) (p0 t)) (mul_nonneg Q0 (N0 t B)))
      (mul_nonneg (nat_real_nonnegative n) (mul_nonneg M0 M0))
    have Y := mul_nonneg (mul_nonneg H0 (mul_nonneg (s0 t) (s0 t)))
      (mul_nonneg (nat_real_nonnegative n) (finSum_nonneg (fun i=>N t (o i)*N t (o i)) (fun j=>mul_nonneg (N0 t (o j)) (N0 t (o j)))))
    dsimp [b,ff,rr,qb] at X Y ⊢
    exact mul_nonneg X (by grind only)
  obtain ⟨Ja,Ha⟩ := al (1/2) (by grind)
  obtain ⟨Jb,Hb⟩ := bl 1 (by grind)
  let τ := fun t=>t+(Ja+Jb)
  have tail (g : Nat→R) (v : R) (h : RealConverges g v) : RealConverges (fun t=>g (τ t)) v :=
    convergence_after_common_tail _ _ h (Ja+Jb)
  have normbound t C E : realAbs (dot (Z t C) (Z t E))≤N t C*N t E := by
    have U := coord_dot_size_bound (Z t C) (Z t E)
    have C0 := coord_size_nonnegative (Z t C)
    have E0 := coord_size_nonnegative (Z t E)
    dsimp [N,centroidRawProfile]
    apply multiscale_abs_of_box
    exact ⟨by grind,by grind⟩
  have hcap t : Hx t≤N t B*N t B := by
    have P := orthogonal_residual_squared_le_source (W t) (hW t) (V t)
    have U := (realAbs_bounds (dot (V t) (V t))).2.2
    exact le_trans P (le_trans U (normbound t B B))
  have lines t : dot (ar t) (br t)=ρ t*Hx t := by
    rw [show ar t=(fun j=>ρ t*br t j) from funext (line t),dot_scale_left_real]
  have bounds t :
      θ (τ t)*(K-Cb (τ t))≤L+γ (τ t)*(2*(N (τ t) B*N (τ t) B)) ∧
      0≤(θ (τ t)*ρ (τ t)+γ (τ t))*Hx (τ t) ∧
      (θ (τ t)*ρ (τ t)+γ (τ t))*Hx (τ t)≤K+1 := by
    have pa := (Ha (τ t) (by dsimp [τ];omega)).1
    have pb := (Hb (τ t) (by dsimp [τ];omega)).1
    have er := err (τ t)
    rw [lines] at er
    have P := clipped_ray_cross_budget K (Cb (τ t)) (ρ (τ t)) (Hx (τ t)) (a (τ t)) (b (τ t))
      (by have B:=b0 (τ t);grind only) (upper (τ t)) (AwgnFieldProjection.dot_self_nonneg _) (by grind only) er
    change θ (τ t)*(K-Cb (τ t))≤2*(K+b (τ t))+2*γ (τ t)*Hx (τ t) ∧ _ at P
    have C := mul_le_mul_of_nonneg_left (hcap (τ t)) (mul_nonneg (by grind : (0:R)≤2) (aγ (τ t)))
    dsimp [L]
    exact ⟨by grind only,P.2.1,by grind only⟩
  let XR := fun t=>orthogonalResidual (W t) (hW t) (X t)
  have lineX t : XR t=(fun j=>(θ t*ρ t+γ t)*br t j) := by
    unfold XR X
    rw [orthogonal_residual_vector_mix]
    funext j
    change θ t*ar t j+γ t*br t j=(θ t*ρ t+γ t)*br t j
    rw [line]
    grind only
  have bounded t : realAbs (dot (XR (τ t)) (br (τ t)))≤K+1 := by
    rw [lineX,dot_scale_left_real]
    change realAbs ((θ (τ t)*ρ (τ t)+γ (τ t))*Hx (τ t))≤K+1
    unfold realAbs
    simp only [(bounds t).2.1,ite_true]
    exact (bounds t).2.2
  have divg := normalized_ray_dot_diverges br Y vB w bL nb wbL wb0 (fun _ _=>rfl)
  have line' t : ∃ c:R,XR t=(fun j=>c*Y t j) :=
    line_in_normalized_ray XR br Y w wb0 (fun _ _=>rfl) (fun t=>⟨_,lineX t⟩) t
  have zero : ∀ j,RealConverges (fun t=>XR (τ t) j) 0 :=
    normal_line_tends_zero_of_cross_bound (fun t=>XR (τ t)) (fun t=>Y (τ t)) (fun t=>br (τ t))
      (fun _=>1) vB (K+1) (fun t=>line' (τ t)) (fun j=>tail _ _ (bL j))
      (by simpa only [Lean.Grind.Semiring.one_mul] using divergence_after_common_tail _ divg (Ja+Jb))
      ⟨0,fun t _=>by simpa only [Lean.Grind.Semiring.one_mul] using bounded t⟩
  have d0 t : 0≤D t := by dsimp [D];have A:=capBF t;grind only
  have dl : RealConverges (fun t=>s t*D t) 0 := by
    apply nonnegative_squeeze_zero _ (fun t=>K*s t+(s t*N t B)*N t F)
    · have P := limit_mul _ _ _ _ (limit_const K) sl
      have U := limit_mul _ _ _ _ sb nL
      simpa only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add] using limit_add _ _ _ _ P U
    · exact fun t=>mul_nonneg (s0 t) (d0 t)
    · intro t
      have P := (realAbs_bounds (dot (V t) (Z t F))).2.1
      have H := normbound t B F
      change realAbs (dot (V t) (Z t F))≤N t B*N t F at H
      have wt := mul_le_mul_of_nonneg_left H (s0 t)
      have P' := mul_le_mul_of_nonneg_left P (s0 t)
      dsimp [D]
      grind only
  let capF := (n:R)*(M*M)
  let κ := fun t=>2*(S*s t+(G*(s t*s t)*(p t*s t))*((n:R)*LA t))
  let J := fun t=>2*(H*(s t*s t))*(p t*s t)*capF*N t B
  let HB := fun t=>2*(N t B*N t B)
  let aF := fun t=>((1+c)*(p t*s t)*(S*s t)*((n:R)*LA t))+(n:R)*((κ t*HB t+L*HB t*(S*s t))*(S*s t))
  let bF := fun t=>(n:R)*((κ t*L+θ t*J t)*(S*s t)*D t)+((1+c)*θ t*(p t*s t))*(Q*N t F)*s t*capF
  obtain ⟨afL,bfL⟩ := owned_clipped_correction_limits (n:=n)
    p s LA (fun t=>N t B) (fun t=>N t F) κ J θ D S G H Q L c capF nf
    pL la sl sb nL dl aθ bθ (fun _=>rfl) (fun _=>rfl)
  have cv t := physical_owned_clipped_three_budget (W (τ t)) (hW (τ t)) o (Z (τ t)) A B F ab af bf
    (α (τ t)) (α0 (τ t)) (α1 (τ t)) (θ (τ t)) (γ (τ t)) (aθ (τ t)) (aγ (τ t)) (sγ (τ t))
    (LA (τ t)) M K (s (τ t)) S G H Q L c (s0 (τ t)) S0 G0 H0 Q0 (la0 (τ t)) M0 L0 c0 ql
    (bal (τ t)) (free (τ t)) (capAB (τ t)) (capAF (τ t)) (capBF (τ t)) (sg (τ t))
    (fun i j=>sm (τ t) j _ (am i)) (fun j=>sm (τ t) j _ fm) (cg (τ t))
    (fun i j=>cm (τ t) j _ (am i)) (fun j=>cm (τ t) j _ bm) (fun j=>cm (τ t) j _ fm) (small (τ t))
    (clipped_ray_scale (ρ (τ t)) _ _ c (mul_nonneg (mul_nonneg (by grind) Q0) (N0 _ _)) (ratio (τ t)))
    (bounds t).1
  have posF t : 0≤aF t ∧ 0≤bF t := by
    have R1 := mul_nonneg (s0 t) (s0 t)
    have R2 := mul_nonneg (p0 t) (s0 t)
    have R3 := mul_nonneg S0 (s0 t)
    have R4 := mul_nonneg (nat_real_nonnegative n) (la0 t)
    have R5 := mul_nonneg (mul_nonneg G0 R1) (mul_nonneg R2 R4)
    have k0 : 0≤κ t := by dsimp [κ];grind only
    have h0 : 0≤HB t := mul_nonneg (by grind) (mul_nonneg (N0 _ _) (N0 _ _))
    have cf0 : 0≤capF := mul_nonneg (nat_real_nonnegative n) (mul_nonneg M0 M0)
    have j0 : 0≤J t := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by grind) (mul_nonneg H0 R1)) R2) cf0) (N0 _ _)
    have Aa := mul_nonneg (mul_nonneg (mul_nonneg (by grind : (0:R)≤1+c) R2) R3) R4
    have Ab := mul_nonneg k0 h0
    have Ac := mul_nonneg (mul_nonneg L0 h0) R3
    have B1 := mul_nonneg (mul_nonneg (mul_nonneg (nat_real_nonnegative n) (show 0≤κ t*L+θ t*J t by
      have a := mul_nonneg k0 L0
      have b := mul_nonneg (aθ t) j0
      grind only)) R3) (d0 t)
    have B2 := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by grind : (0:R)≤1+c) (aθ t)) R2)
      (mul_nonneg Q0 (N0 t F))) (s0 t)) cf0
    dsimp [aF,bF]
    have A1 := mul_nonneg (mul_nonneg (nat_real_nonnegative n) (show 0≤κ t*HB t+L*HB t*(S*s t) by grind only)) R3
    exact ⟨by grind only,by grind only⟩
  let raw := fun t=>dot (X (τ t)) (Z (τ t) F)
  let pr := fun t=>dot (XR (τ t)) (orthogonalResidual (W (τ t)) (hW (τ t)) (Z (τ t) F))
  have pr0 : RealConverges pr 0 := by
    simpa only [dot_comm (fun _ : Fin d=>(0:R)),AwgnFieldProjection.dot_zero_right] using
      limit_dot _ _ _ _ zero (fun j=>tail _ _ (fL j))
  have low := finite_receiver_actual_vanishes raw pr (fun t=>aF (τ t)) (fun t=>bF (τ t)) (fun _=>1) K 1
    (tail _ _ afL) (tail _ _ bfL) (limit_const 1) (fun t=>(posF (τ t)).1) (fun t=>(posF (τ t)).2)
    (fun _=>by grind) (fun t=>(cv t).1) pr0
    (fun t=>by
      rw [Lean.Grind.Semiring.one_mul]
      have I := (cv t).2
      dsimp [aF,bF,capF,HB,κ,J,raw,pr,XR,X,p,N,U,V,D] at I ⊢
      exact le_trans I (by grind only))
  intro ε he
  obtain ⟨N',hh⟩ := low ε he
  refine ⟨N'+Ja+Jb,fun t ht=>?_⟩
  have e : τ (t-(Ja+Jb))=t := by dsimp [τ];omega
  have I := hh (t-(Ja+Jb)) (by omega)
  change dot (X (τ (t-(Ja+Jb)))) (Z (τ (t-(Ja+Jb))) F)-0<ε ∧
    0-dot (X (τ (t-(Ja+Jb)))) (Z (τ (t-(Ja+Jb))) F)<ε at I
  rwa [e] at I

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
