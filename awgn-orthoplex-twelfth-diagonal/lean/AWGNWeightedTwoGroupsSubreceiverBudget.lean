import AWGNPhysicalOwnedSubreceiver

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates finSum coordinates CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

/-- A uniform projection budget for two independently balanced heavy groups. -/
theorem physical_owned_two_groups_subreceiver_budget {m d n a b : Nat}
    (W : Fin n→Fin d→R) (hW : CoordinateIndependent W)
    (owner : Fin n→CentroidBlock m) (z : CentroidBlock m→Fin d→R)
    (A : Fin a→CentroidBlock m) (B : Fin b→CentroidBlock m) (disj : ∀ i j,A i≠B j)
    (α : Fin a→R) (β θ : Fin b→R) (LA LB M K s S G H Q : R)
    (s0 : 0≤s) (S0 : 0≤S) (G0 : 0≤G) (H0 : 0≤H) (Q0 : 0≤Q)
    (a0 : 0≤LA) (b0 : 0≤LB) (M0 : 0≤M)
    (α0 : ∀ i,0≤α i) (α1 : finSum α=1) (β0 : ∀ i,0≤β i) (β1 : finSum β=1) (θ0 : ∀ i,0≤θ i) (θb : ∀ i,θ i≤β i)
    (bal : ∀ i,centroidRawProfile (z (A i))≤LA*α i)
    (balB : ∀ i,centroidRawProfile (z (B i))≤LB*β i)
    (free : ∀ j,(∀ i,owner j≠A i)→(∀ i,owner j≠B i)→centroidRawProfile (z (owner j))≤M)
    (upper : ∀ i j,dot (z (A i)) (z (B j))≤K)
    (gsharp : ∀ i j,owner i≠owner j→realAbs (axisDefect W i j)≤(G*(s*s))*(K-dot (z (owner i)) (z (owner j))))
    (xsharp : ∀ i j,owner j≠A i→realAbs (dot (W j) (z (A i)))≤(S*s)*(K-dot (z (owner j)) (z (A i))))
    (ysharp : ∀ i j,owner i≠B j→realAbs (dot (W i) (z (B j)))≤(S*s)*(K-dot (z (owner i)) (z (B j))))
    (gcoarse : ∀ i j,realAbs (axisDefect W i j)≤(H*(s*s))*centroidRawProfile (z (owner i))*centroidRawProfile (z (owner j)))
    (xcoarse : ∀ i j,realAbs (dot (z (A i)) (W j))≤(Q*s)*centroidRawProfile (z (A i))*centroidRawProfile (z (owner j)))
    (ycoarse : ∀ i j,realAbs (dot (z (B i)) (W j))≤(Q*s)*centroidRawProfile (z (B i))*centroidRawProfile (z (owner j)))
    (small : (H*(s*s))*finSum (fun i=>centroidRawProfile (z (owner i))*centroidRawProfile (z (owner i)))≤1/2) :
    let U := coordinates (fun i=>z (A i)) α
    let V := coordinates (fun i=>z (B i)) β
    let V' := coordinates (fun i=>z (B i)) θ
    let Qb := Q*finSum (fun i=>β i*centroidRawProfile (z (B i)))
    let SB0 := finSum (fun i=>centroidRawProfile (z (owner i))*centroidRawProfile (z (owner i)))
    let P := 2*(Q*finSum (fun i=>α i*centroidRawProfile (z (A i))))
    let a' := s*s*P*((n:R)*LA)
    let b' := s*s*Qb*((n:R)*LB)
    let r' := H*(s*s)*((n:R)*SB0)
    let f' := s*s*P*Qb*((n:R)*(M*M))
    realAbs (dot U V'-dot (orthogonalResidual W hW U) (orthogonalResidual W hW V'))≤
      (S*a'+2*b'*(S+G*a'))*(K-dot U V)+f'*(1+2*r') := by
  intro U V V' Qb SB0 P aa bb rr ff
  have s2 := mul_nonneg s0 s0
  obtain ⟨u,v,f,p,len,rs,fre,Rb⟩ := physical_owned_subreceiver_projection_bound W hW owner z A B
    disj α β θ LA LB K (S*s) (G*(s*s)) (H*(s*s)) (Q*s)
    (mul_nonneg S0 s0) (mul_nonneg G0 s2) (mul_nonneg H0 s2) (mul_nonneg Q0 s0) a0 b0
    α0 β0 θ0 θb bal balB upper gsharp xsharp ysharp gcoarse xcoarse ycoarse small
  let F := fun j=>centroidRawProfile (z (owner (p j)))
  let SB := finSum (fun j=>F (triB j)*F (triB j))
  let SF := finSum (fun j=>F (triF j)*F (triF j))
  have Gap := weighted_centroid_deficit_identity (fun i=>z (A i)) (fun j=>z (B j)) α β K α1 β1
  have Vb := Rb
  dsimp only at Vb
  rw [Gap] at Vb
  let D := K-dot U V
  have E1 : 2*((Q*s)*finSum (fun i=>α i*centroidRawProfile (z (A i))))=P*s := by dsimp [P];grind only
  have E2 : (Q*s)*finSum (fun j=>β j*centroidRawProfile (z (B j)))=Qb*s := by dsimp [Qb];grind only
  rw [E1,E2,owned_projection_budget_factorization] at Vb
  have SFi j : F (triF j)≤M := free (p (triF j)) (fre j).1 (fre j).2
  have sF : SF≤(n:R)*(M*M) := by
    have U := AwgnFieldProjection.finSum_le (fun i=>F (triF i)*F (triF i)) (fun _=>(M*M))
      (fun i=>le_trans (mul_le_mul_of_nonneg_right (SFi i) (centroid_raw_profile_nonneg _))
        (mul_le_mul_of_nonneg_left (SFi i) M0))
    rw [finSum_const_real] at U
    exact le_trans U (mul_le_mul_of_nonneg_right (nat_real_le (show f≤n by omega)) (mul_nonneg M0 M0))
  have SB00 : 0≤SB0 := AwgnFieldProjection.finSum_nonneg _
    (fun i=>mul_nonneg (centroid_raw_profile_nonneg _) (centroid_raw_profile_nonneg _))
  have sB : SB≤(n:R)*SB0 := by
    have B j : F (triB j)*F (triB j)≤SB0 :=
      finite_sum_entry_le (fun i=>centroidRawProfile (z (owner i))*centroidRawProfile (z (owner i)))
        (fun i=>mul_nonneg (centroid_raw_profile_nonneg _) (centroid_raw_profile_nonneg _)) (p (triB j))
    have U := AwgnFieldProjection.finSum_le _ _ B
    rw [finSum_const_real] at U
    exact le_trans U (mul_le_mul_of_nonneg_right (nat_real_le (show v≤n by omega)) SB00)
  have uN : (u:R)≤(n:R) := nat_real_le (by omega)
  have vN : (v:R)≤(n:R) := nat_real_le (by omega)
  have P0 : 0≤P := mul_nonneg (by grind) (mul_nonneg Q0
    (AwgnFieldProjection.finSum_nonneg _ (fun i=>mul_nonneg (α0 i) (centroid_raw_profile_nonneg _))))
  have Qb0 : 0≤Qb := mul_nonneg Q0
    (AwgnFieldProjection.finSum_nonneg _ (fun i=>mul_nonneg (β0 i) (centroid_raw_profile_nonneg _)))
  have D0 : 0≤D := by
    unfold D
    rw [←Gap]
    exact AwgnFieldProjection.finSum_nonneg _ (fun j=>mul_nonneg (β0 j)
      (AwgnFieldProjection.finSum_nonneg _ (fun i=>mul_nonneg (α0 i) (by have H:=upper i j;grind only))))
  let la := s*s*P*((u:R)*LA)
  let lb := s*s*Qb*((v:R)*LB)
  let sr := H*(s*s)*SB
  let sf := s*s*P*Qb*SF
  have la0 : 0≤la := mul_nonneg (mul_nonneg s2 P0) (mul_nonneg (nat_real_nonnegative u) a0)
  have lb0 : 0≤lb := mul_nonneg (mul_nonneg s2 Qb0) (mul_nonneg (nat_real_nonnegative v) b0)
  have sr0 : 0≤sr := mul_nonneg (mul_nonneg H0 s2)
    (AwgnFieldProjection.finSum_nonneg (fun j : Fin v=>F (triB j)*F (triB j)) (fun j=>mul_nonneg (centroid_raw_profile_nonneg _) (centroid_raw_profile_nonneg _)))
  have sf0 : 0≤sf := mul_nonneg (mul_nonneg (mul_nonneg s2 P0) Qb0)
    (AwgnFieldProjection.finSum_nonneg (fun j : Fin f=>F (triF j)*F (triF j)) (fun j=>mul_nonneg (centroid_raw_profile_nonneg _) (centroid_raw_profile_nonneg _)))
  have A' : la≤aa := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right uN a0) (mul_nonneg s2 P0)
  have B' : lb≤bb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right vN b0) (mul_nonneg s2 Qb0)
  have R' : sr≤rr := mul_le_mul_of_nonneg_left sB (mul_nonneg H0 s2)
  have F' : sf≤ff := mul_le_mul_of_nonneg_left sF (mul_nonneg (mul_nonneg s2 P0) Qb0)
  have ca := mul_le_mul_of_nonneg_left A' S0
  have cg := mul_le_mul_of_nonneg_left A' G0
  have cg' : S+G*la≤S+G*aa := by grind only
  have T := le_trans (mul_le_mul_of_nonneg_left cg' lb0)
    (mul_le_mul_of_nonneg_right B' (show 0≤S+G*aa by
      have U := mul_nonneg G0 (AwgnFieldToolkit.le_trans la0 A')
      grind only))
  have finishA := mul_le_mul_of_nonneg_right (show S*la+2*lb*(S+G*la)≤S*aa+2*bb*(S+G*aa) by grind only) D0
  have finishB := le_trans
    (mul_le_mul_of_nonneg_left (show 1+2*sr≤1+2*rr by grind only) sf0)
    (mul_le_mul_of_nonneg_right F' (show 0≤1+2*rr by have H:=le_trans sr0 R';grind only))
  change realAbs (dot U V'-dot (orthogonalResidual W hW U) (orthogonalResidual W hW V'))≤
    (S*la+2*lb*(S+G*la))*D+sf*(1+2*sr) at Vb
  dsimp only [D] at finishA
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
