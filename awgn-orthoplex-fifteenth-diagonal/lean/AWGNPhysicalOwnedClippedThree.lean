import AWGNOwnedClippedThreeGram
import AWGNOwnedFrameReindex
import AWGNPhysicalOwnedFinite

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm finSum finSum_nonneg finSum_scale coordinates CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

set_option maxHeartbeats 1500000 in
theorem physical_owned_clipped_three_budget {m d n a : Nat}
    (W : Fin n→Fin d→R) (hW : CoordinateIndependent W)
    (o : Fin n→CentroidBlock m) (z : CentroidBlock m→Fin d→R)
    (A : Fin a→CentroidBlock m) (B F : CentroidBlock m)
    (ab : ∀ i,A i≠B) (af : ∀ i,A i≠F) (bf : B≠F)
    (α : Fin a→R) (α0 : ∀ i,0≤α i) (α1 : finSum α=1)
    (θ γ : R) (θ0 : 0≤θ) (γ0 : 0≤γ) (θγ : θ+γ=1)
    (LA M K s S G H Q L c : R)
    (s0 : 0≤s) (S0 : 0≤S) (G0 : 0≤G) (H0 : 0≤H) (Q0 : 0≤Q)
    (la0 : 0≤LA) (M0 : 0≤M) (L0 : 0≤L) (c0 : 0≤c) (ql : Q≤L*S)
    (bal : ∀ i,centroidRawProfile (z (A i))≤LA*α i)
    (free : ∀ j,(∀ i,o j≠A i)→o j≠B→centroidRawProfile (z (o j))≤M)
    (upper : ∀ i,dot (z (A i)) (z B)≤K)
    (fcap : ∀ i,dot (z (A i)) (z F)≤K)
    (bcap : dot (z B) (z F)≤K)
    (gs : ∀ i j,o i≠o j→realAbs (axisDefect W i j)≤(G*(s*s))*(K-dot (z (o i)) (z (o j))))
    (as' : ∀ i j,o j≠A i→realAbs (dot (W j) (z (A i)))≤(S*s)*(K-dot (z (o j)) (z (A i))))
    (fs : ∀ j,o j≠F→realAbs (dot (W j) (z F))≤(S*s)*(K-dot (z (o j)) (z F)))
    (gc : ∀ i j,realAbs (axisDefect W i j)≤(H*(s*s))*centroidRawProfile (z (o i))*centroidRawProfile (z (o j)))
    (ac : ∀ i j,realAbs (dot (z (A i)) (W j))≤(Q*s)*centroidRawProfile (z (A i))*centroidRawProfile (z (o j)))
    (bc : ∀ j,realAbs (dot (z B) (W j))≤(Q*s)*centroidRawProfile (z B)*centroidRawProfile (z (o j)))
    (fc : ∀ j,realAbs (dot (z F) (W j))≤(Q*s)*centroidRawProfile (z F)*centroidRawProfile (z (o j)))
    (small : (H*(s*s))*finSum (fun j=>centroidRawProfile (z (o j))*centroidRawProfile (z (o j)))≤1/2) :
    let U := coordinates (fun i=>z (A i)) α
    let V := z B
    let X := vectorMix U V θ γ
    let p := 2*(Q*finSum (fun i=>α i*centroidRawProfile (z (A i))))
    let NB := centroidRawProfile V
    let NF := centroidRawProfile (z F)
    let Hbx := 2*(NB*NB)
    let capF := (n:R)*(M*M)
    let κ := 2*(S*s+(G*(s*s)*(p*s))*((n:R)*LA))
    let J := 2*(H*(s*s))*(p*s)*capF*NB
    let E := K-dot U V
    let D := K-dot V (z F)
    let EW := K-dot X (z F)
    γ*(2*Q*NB)≤c*θ*p →
    θ*E≤L+γ*Hbx →
    dot X (z F)≤K ∧
    realAbs (dot X (z F)-dot (orthogonalResidual W hW X) (orthogonalResidual W hW (z F)))≤
      (((1+c)*(p*s)*(S*s)*((n:R)*LA))+(n:R)*((κ*Hbx+L*Hbx*(S*s))*(S*s)))*EW+
      (n:R)*((κ*L+θ*J)*(S*s)*D)+((1+c)*θ*(p*s))*(Q*NF)*s*capF := by
  classical
  intro U V X p NB NF Hbx capF κ J E D EW control clipped
  let SA := fun j=>decide (∃ i,o j=A i)
  let SB := fun j=>decide (o j=B)
  obtain ⟨u,v,f,r,q,eq,hr,hq,ha,hb,hf⟩ := finite_row_owners_three_groups SA SB
  obtain ⟨hind,same⟩ := orthogonal_residual_reindex_size eq W r q hr hq hW
  let WW := fun i=>W (r i)
  have ma i : ∃ j,o (r (triA i))=A j := by simpa only [SA,decide_eq_true_eq] using ha i
  let ρ := fun i=>Classical.choose (ma i)
  have ea i : o (r (triA i))=A (ρ i) := Classical.choose_spec (ma i)
  have eb i : o (r (triB i))=B := by simpa only [SB,decide_eq_true_eq] using (hb i).2
  have fm i : (∀ j,o (r (triF i))≠A j) ∧ o (r (triF i))≠B := by
    have A := (hf i).1
    have B' := (hf i).2
    simp only [SA,decide_eq_false_iff_not] at A
    simp only [SB,decide_eq_false_iff_not] at B'
    exact ⟨fun j e=>A ⟨j,e⟩,B'⟩
  let N := fun i=>centroidRawProfile (z (o (r i)))
  have nb j : N (triB j)=NB := by dsimp [N,NB,V]; rw [eb]
  have n0 j : 0≤N j := centroid_raw_profile_nonneg _
  have nb0 : 0≤NB := centroid_raw_profile_nonneg _
  have nc0 : 0≤NF := centroid_raw_profile_nonneg _
  have rt i j : axisDefect WW i j=axisDefect W (r i) (r j) := by
    by_cases e : i=j
    · subst j; simp [axisDefect,WW]
    · have ne : r i≠r j := fun t=>e ((hr i).symm.trans ((congrArg q t).trans (hr j)))
      simp [axisDefect,WW,e,ne]
  have ss : finSum (fun i=>N i*N i)=finSum (fun i=>centroidRawProfile (z (o i))*centroidRawProfile (z (o i))) := by
    subst n
    exact fin_sum_reindex r q hr hq (fun i=>centroidRawProfile (z (o i))*centroidRawProfile (z (o i)))
  have smallr : (H*(s*s))*finSum (fun i=>N i*N i)≤1/2 := by rwa [ss]
  have Gc i j : realAbs (axisDefect WW i j)≤(H*(s*s))*N i*N j := by rw [rt]; exact gc (r i) (r j)
  let AGap := fun i=>K-dot (z (A i)) (z B)
  let FGap := fun i=>K-dot (z (A i)) (z F)
  have amp i : 0≤AGap i := by dsimp [AGap]; have h:=upper i;grind only
  have fmp i : 0≤FGap i := by dsimp [FGap]; have h:=fcap i;grind only
  have eqU T : finSum (fun i=>α i*(K-dot (z (A i)) T))=K-dot U T := by
    have C : (fun i=>α i*(K-dot (z (A i)) T))=(fun i=>K*α i-α i*dot T (z (A i))) := by
      funext i
      rw [dot_comm T]
      grind only
    rw [C,AwgnFieldProjection.finSum_sub,finSum_scale,α1,dot_comm U]
    dsimp [U]
    rw [AwgnFieldProjection.dot_coordinates]
    grind only
  have eqE : finSum (fun i=>α i*AGap i)=E := eqU _
  have d0 : 0≤D := by dsimp [D,V];grind only
  have fd0 : 0≤finSum (fun i=>α i*FGap i) := finSum_nonneg _ (fun i=>mul_nonneg (α0 i) (fmp i))
  have mixdef : EW=θ*finSum (fun i=>α i*FGap i)+γ*D := by
    rw [eqU]
    dsimp [EW,X,D]
    rw [vector_mix_dot_left]
    grind only
  have kl : θ*finSum (fun i=>α i*FGap i)≤EW := by
    rw [mixdef]; have J := mul_nonneg γ0 d0;grind only
  have kr : γ*D≤EW := by rw [mixdef];have J := mul_nonneg θ0 fd0;grind only
  have ew0 : 0≤EW := le_trans (mul_nonneg θ0 fd0) kl
  let g := projectionCoefficients WW hind U
  let h := projectionCoefficients WW hind V
  let y := fun i=>dot (z F) (WW i)
  have p0 : 0≤p := mul_nonneg (by grind) (mul_nonneg Q0 (finSum_nonneg _ (fun i=>mul_nonneg (α0 i) (centroid_raw_profile_nonneg _))))
  have ga i : realAbs (g i)≤(p*s)*N i := by
    have L := (weighted_source_profile WW hind (fun i=>z (A i)) α (fun i=>centroidRawProfile (z (A i))) N
      (Q*s) (H*(s*s)) (mul_nonneg Q0 s0) (mul_nonneg H0 (mul_nonneg s0 s0)) α0
      (fun i=>centroid_raw_profile_nonneg _) n0 Gc smallr (fun i j=>ac i (r j)) i).2
    change realAbs (g i)≤_ at L
    dsimp [p]
    exact le_trans L (by grind only)
  have hb' i : realAbs (h i)≤((2*Q*NB)*s)*N i := by
    have L := (weighted_source_profile WW hind (fun _ : Fin 1=>V) (fun _=>1) (fun _=>NB) N
      (Q*s) (H*(s*s)) (mul_nonneg Q0 s0) (mul_nonneg H0 (mul_nonneg s0 s0))
      (fun _=>by grind) (fun _=>nb0) n0 Gc smallr (fun _ j=>bc (r j)) i).2
    have one : coordinates (fun _ : Fin 1=>V) (fun _=>1)=V := by
      funext j
      unfold coordinates
      simp only [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
        AwgnFieldToolkit.add_zero,Lean.Grind.Semiring.one_mul]
    rw [one] at L
    simp only [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero,Lean.Grind.Semiring.one_mul] at L
    change realAbs (h i)≤_ at L
    exact le_trans L (by grind only)
  have cB0 : 0≤H*(s*s) := mul_nonneg H0 (mul_nonneg s0 s0)
  let SF := finSum (fun i=>N (triF i)*N (triF i))
  have sf0 : 0≤SF := finSum_nonneg _ (fun _=>mul_nonneg (n0 _) (n0 _))
  have nu : (u:R)≤(n:R) := nat_real_le (by omega)
  have nv : (v:R)≤(n:R) := nat_real_le (by omega)
  have nf : (f:R)≤(n:R) := nat_real_le (by omega)
  have sf : SF≤capF := by
    have L := AwgnFieldProjection.finSum_le (fun i=>N (triF i)*N (triF i)) (fun _=>M*M) (fun i=>by
      have F : N (triF i)≤M := free (r (triF i)) (fm i).1 (fm i).2
      exact le_trans (mul_le_mul_of_nonneg_right F (n0 _)) (mul_le_mul_of_nonneg_left F M0))
    rw [finSum_constant] at L
    exact le_trans L (mul_le_mul_of_nonneg_right nf (mul_nonneg M0 M0))
  have smB : (H*(s*s))*((v:R)*(NB*NB))≤1/2 := by
    have H' := smallr
    rw [finSum_three_blocks] at H'
    simp only [nb,finSum_constant] at H'
    have I := mul_nonneg cB0 (finSum_nonneg (fun i=>N (triA i)*N (triA i)) (fun i=>mul_nonneg (n0 _) (n0 _)))
    have Jj := mul_nonneg cB0 sf0
    dsimp [SF] at Jj
    grind only
  let κ' := 2*(S*s+(G*(s*s)*(p*s))*((u:R)*LA))
  let J' := 2*(H*(s*s))*(p*s)*SF*NB
  have gs' j i : realAbs (axisDefect WW (triB j) (triA i))≤(G*(s*s))*AGap (ρ i) := by
    rw [rt]
    have t := gs (r (triB j)) (r (triA i)) (fun h=>ab (ρ i) ((ea i).symm.trans (h.symm.trans (eb j))))
    rw [ea,eb,dot_comm (z B)] at t
    exact t
  have rhs j : realAbs (dot U (WW (triB j)))≤(S*s)*finSum (fun i=>α i*AGap i) := by
    rw [dot_comm]
    dsimp [U]
    rw [AwgnFieldProjection.dot_coordinates]
    have C i : realAbs (α i*dot (WW (triB j)) (z (A i)))≤(S*s)*(α i*AGap i) := by
      have Bs := as' i (r (triB j)) (fun e=>ab i (e.symm.trans (eb j)))
      rw [eb,dot_comm (z B)] at Bs
      have P := abs_product_of_caps (α i) (dot (WW (triB j)) (z (A i))) (α i) ((S*s)*AGap i)
        (by unfold realAbs;rw [ite_eq_left (α0 i)];exact AwgnFieldToolkit.le_refl) Bs
      exact le_trans P (by grind only)
    have L := abs_sum_of_caps _ _ C
    rwa [finSum_scale] at L
  have gaB j : realAbs (g (triB j))≤κ'*E+J' := by
    have rowB := owned_gram_single_target_rows ρ (fun i=>N (triA i)) NB (fun i=>N (triF i)) α AGap
      (fun i=>g (triA i)) (fun i=>g (triB i)) (fun i=>dot U (WW (triB i))) (fun i=>g (triF i))
      (fun j i=>axisDefect WW (triB j) (triA i)) (fun j i=>axisDefect WW (triB j) (triB i))
      (fun j i=>axisDefect WW (triB j) (triF i))
      (S*s) (G*(s*s)) (H*(s*s)) (p*s) LA
      (mul_nonneg S0 s0) (mul_nonneg G0 (mul_nonneg s0 s0)) cB0 (mul_nonneg p0 s0) la0
      nb0 (fun _=>n0 _) α0 amp (fun i=>by dsimp [N];rw [ea];exact bal _) smB (fun _=>ga _) (fun _=>ga _) rhs gs'
      (fun j i=>by simpa only [nb] using Gc (triB j) (triB i))
      (fun j i=>by simpa only [nb] using Gc (triB j) (triF i))
      (fun j=>by
        have I := projection_as_gram_solve WW hind U (triB j)
        change g (triB j)=dot U (WW (triB j))+_ at I
        rw [finSum_three_blocks] at I
        grind only)
      j
    change realAbs (g (triB j))≤κ'*(finSum (fun i=>α i*AGap i))+J' at rowB
    rw [eqE] at rowB
    exact rowB
  have e0 : 0≤E := by rw [←eqE];exact finSum_nonneg _ (fun i=>mul_nonneg (α0 i) (amp i))
  have k0 : 0≤κ := by
    have P := mul_nonneg (mul_nonneg (mul_nonneg G0 (mul_nonneg s0 s0)) (mul_nonneg p0 s0)) (mul_nonneg (nat_real_nonnegative n) la0)
    have J := mul_nonneg S0 s0
    dsimp [κ]
    grind only
  have kb : κ'≤κ := by
    have P := mul_le_mul_of_nonneg_right nu la0
    have c := mul_le_mul_of_nonneg_left P (mul_nonneg (mul_nonneg G0 (mul_nonneg s0 s0)) (mul_nonneg p0 s0))
    dsimp [κ',κ]
    grind only
  have jcmp : J'≤J := by
    have I := mul_le_mul_of_nonneg_left sf (mul_nonneg (mul_nonneg (by grind : (0:R)≤2) cB0) (mul_nonneg p0 s0))
    have F := mul_le_mul_of_nonneg_right I nb0
    exact F
  have J0 : 0≤J := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by grind) cB0) (mul_nonneg p0 s0))
    (mul_nonneg (nat_real_nonnegative n) (mul_nonneg M0 M0))) nb0
  have hbB j : realAbs (h (triB j))≤L*Hbx*(S*s) := by
    have b := hb' (triB j)
    rw [nb] at b
    have C := mul_le_mul_of_nonneg_right ql (mul_nonneg (mul_nonneg (by grind : (0:R)≤2) s0) (mul_nonneg nb0 nb0))
    dsimp [Hbx]
    exact le_trans b (by grind only)
  have gaBt j : realAbs (g (triB j))≤κ*E+J := le_trans (gaB j) (by
    have c := mul_le_mul_of_nonneg_right kb e0
    grind only)
  have yA i : realAbs (y (triA i))≤(S*s)*FGap (ρ i) := by
    have b := fs (r (triA i)) (fun e=>af (ρ i) ((ea i).symm.trans e))
    rw [ea,dot_comm (W (r (triA i)))] at b
    exact b
  have yB i : realAbs (y (triB i))≤(S*s)*D := by
    have b := fs (r (triB i)) (fun e=>bf ((eb i).symm.trans e))
    rw [eb,dot_comm (W (r (triB i)))] at b
    exact b
  have yF i : realAbs (y (triF i))≤(Q*NF)*s*N (triF i) := by
    have b := fc (r (triF i))
    dsimp [y,WW,N,NF]
    exact le_trans b (by grind only)
  have HH : 0≤Hbx := mul_nonneg (by grind) (mul_nonneg nb0 nb0)
  have corr := owned_clipped_three_gram ρ (fun i=>N (triA i)) (fun i=>N (triF i)) α FGap
    (fun i=>g (triA i)) (fun i=>h (triA i)) (fun i=>y (triA i))
    (fun i=>g (triB i)) (fun i=>h (triB i)) (fun i=>y (triB i))
    (fun i=>g (triF i)) (fun i=>h (triF i)) (fun i=>y (triF i))
    θ γ p (2*Q*NB) c s (S*s) LA L Hbx κ J D EW (Q*NF) θ0 γ0 s0 (mul_nonneg S0 s0) p0 c0
    la0 k0 HH L0 α0 (fun _=>n0 _) (fun _=>n0 _) fmp control
    (fun i=>by dsimp [N];rw [ea];exact bal _) (fun _=>ga _) (fun _=>hb' _) yA
    (fun _=>ga _) (fun _=>hb' _) yF E clipped gaBt hbB yB kl kr
  have RR := calc
    realAbs (dot X (z F)-dot (orthogonalResidual WW hind X) (orthogonalResidual WW hind (z F))) =
       realAbs ((finSum (fun i=>(θ*g (triA i)+γ*h (triA i))*y (triA i))+
         finSum (fun i=>(θ*g (triB i)+γ*h (triB i))*y (triB i)))+
         finSum (fun i=>(θ*g (triF i)+γ*h (triF i))*y (triF i))) := by
      rw [projection_as_pair_score_correction,projection_coefficients_vector_mix,finSum_three_blocks]
      rfl
    _ ≤ _ := corr
  rw [same,same] at RR
  refine ⟨by dsimp [EW] at ew0; grind only,le_trans RR ?_⟩
  have A1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right nu la0)
    (mul_nonneg (mul_nonneg (mul_nonneg (show 0≤1+c by grind only) p0) s0) (mul_nonneg S0 s0))
  have A2 := mul_le_mul_of_nonneg_right nv (mul_nonneg
    (show 0≤κ*Hbx+L*Hbx*(S*s) by
      have A := mul_nonneg k0 HH
      have B := mul_nonneg (mul_nonneg L0 HH) (mul_nonneg S0 s0)
      grind only) (mul_nonneg S0 s0))
  have Ae := mul_le_mul_of_nonneg_right A1 ew0
  have Be := mul_le_mul_of_nonneg_right A2 ew0
  have A3 := mul_le_mul_of_nonneg_right nv
    (mul_nonneg (mul_nonneg (show 0≤κ*L+θ*J by
      have A := mul_nonneg k0 L0
      have B := mul_nonneg θ0 J0
      grind only) (mul_nonneg S0 s0)) d0)
  have A4 := mul_le_mul_of_nonneg_left sf (mul_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (show 0≤1+c by grind only) θ0) (mul_nonneg p0 s0)) (mul_nonneg Q0 nc0))
    s0)
  grind only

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
