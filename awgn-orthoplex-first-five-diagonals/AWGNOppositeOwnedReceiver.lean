import AWGNOppositeWeightedTransfer

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates finSum coordinates CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

/-- Uniformize the finite receiver bound over any choice of the receiver.
Every non-anchor row (including the receiver) has bounded profile. -/
theorem physical_owned_single_receiver_budget {m d n a : Nat}
    (W : Fin n→Fin d→R) (hW : CoordinateIndependent W)
    (owner : Fin n→CentroidBlock m) (z : CentroidBlock m→Fin d→R)
    (A : Fin a→CentroidBlock m) (B : CentroidBlock m) (disj : ∀ i,A i≠B)
    (α : Fin a→R) (LA M K s S G H Q : R)
    (s0 : 0≤s) (S0 : 0≤S) (G0 : 0≤G) (H0 : 0≤H) (Q0 : 0≤Q)
    (a0 : 0≤LA) (M0 : 0≤M)
    (α0 : ∀ i,0≤α i) (α1 : finSum α=1)
    (bal : ∀ i,centroidRawProfile (z (A i))≤LA*α i)
    (bnd : centroidRawProfile (z B)≤M)
    (free : ∀ j,(∀ i,owner j≠A i)→centroidRawProfile (z (owner j))≤M)
    (upper : ∀ i,dot (z (A i)) (z B)≤K)
    (gsharp : ∀ i j,owner i≠owner j→realAbs (axisDefect W i j)≤(G*(s*s))*(K-dot (z (owner i)) (z (owner j))))
    (xsharp : ∀ i j,owner j≠A i→realAbs (dot (W j) (z (A i)))≤(S*s)*(K-dot (z (owner j)) (z (A i))))
    (ysharp : ∀ i,owner i≠B→realAbs (dot (W i) (z B))≤(S*s)*(K-dot (z (owner i)) (z B)))
    (gcoarse : ∀ i j,realAbs (axisDefect W i j)≤(H*(s*s))*centroidRawProfile (z (owner i))*centroidRawProfile (z (owner j)))
    (xcoarse : ∀ i j,realAbs (dot (z (A i)) (W j))≤(Q*s)*centroidRawProfile (z (A i))*centroidRawProfile (z (owner j)))
    (ycoarse : ∀ j,realAbs (dot (z B) (W j))≤(Q*s)*centroidRawProfile (z B)*centroidRawProfile (z (owner j)))
    (small : (H*(s*s))*finSum (fun i=>centroidRawProfile (z (owner i))*centroidRawProfile (z (owner i)))≤1/2) :
    let U := coordinates (fun i=>z (A i)) α
    let P := 2*(Q*finSum (fun i=>α i*centroidRawProfile (z (A i))))
    let a' := s*s*P*((n:R)*LA)
    let b' := s*s*(Q*M)*((n:R)*M)
    let r' := H*(s*s)*((n:R)*(M*M))
    let f' := s*s*P*(Q*M)*((n:R)*(M*M))
    realAbs (dot U (z B)-dot (orthogonalResidual W hW U) (orthogonalResidual W hW (z B)))≤
      (S*a'+2*b'*(S+G*a'))*(K-dot U (z B))+f'*(1+2*r') := by
  intro U P aa bb rr ff
  let Z := fun (_ : Fin 1)=>B
  let e := fun (_ : Fin 1)=>(1:R)
  have one : finSum e=1 := by unfold e;rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size];grind
  have onep : ∀ i,0≤e i := fun _=>by dsimp [e];grind
  have s2 := mul_nonneg s0 s0
  obtain ⟨u,v,f,p,len,rs,fre,Rb⟩ := physical_owned_projection_bound W hW owner z A Z
    (fun i _=>disj i) α e LA M K (S*s) (G*(s*s)) (H*(s*s)) (Q*s)
    (mul_nonneg S0 s0) (mul_nonneg G0 s2) (mul_nonneg H0 s2) (mul_nonneg Q0 s0) a0 M0
    α0 onep bal (fun _=>by dsimp [Z,e];grind)
    (fun i _=>upper i) gsharp xsharp (fun i _=>ysharp i) gcoarse xcoarse (fun _ j=>ycoarse j) small
  let F := fun j=>centroidRawProfile (z (owner (p j)))
  let SB := finSum (fun j=>F (triB j)*F (triB j))
  let SF := finSum (fun j=>F (triF j)*F (triF j))
  have Qs : finSum (fun j=>e j*centroidRawProfile (z (Z j)))=centroidRawProfile (z B) := by
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size];dsimp [Z,e];grind
  have coords : coordinates (fun j=>z (Z j)) e=z B := by
    funext l
    unfold coordinates
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
    dsimp [Z,e]
    grind
  have Gap := weighted_centroid_deficit_identity (fun i=>z (A i)) (fun j=>z (Z j)) α e K α1 one
  rw [coords] at Gap
  have V' := Rb
  dsimp only at V'
  rw [coords,Gap,Qs] at V'
  let D := K-dot U (z B)
  let Qb := Q*centroidRawProfile (z B)
  have E1 : 2*((Q*s)*finSum (fun i=>α i*centroidRawProfile (z (A i))))=P*s := by dsimp [P];grind
  have E2 : (Q*s)*centroidRawProfile (z B)=Qb*s := by dsimp [Qb];grind
  rw [E1,E2,owned_projection_budget_factorization] at V'
  have SBi j : F (triB j)≤M := by
    obtain ⟨i,hi⟩ := rs j
    dsimp [F]
    rwa [hi]
  have SFi j : F (triF j)≤M := free (p (triF j)) (fre j).1
  have rbound : ∀ k (f' : Fin k→R),k≤n→(∀ i,0≤f' i ∧ f' i≤M)→
      finSum (fun i=>f' i*f' i)≤(n:R)*(M*M) := by
    intro k f' kn h
    have A := AwgnFieldProjection.finSum_le (fun i=>f' i*f' i) (fun _=>(M*M))
      (fun i=>le_trans (mul_le_mul_of_nonneg_right (h i).2 (h i).1)
        (mul_le_mul_of_nonneg_left (h i).2 M0))
    rw [finSum_const_real] at A
    exact le_trans A (mul_le_mul_of_nonneg_right (nat_real_le kn) (mul_nonneg M0 M0))
  have sB : SB≤(n:R)*(M*M) :=
    rbound v (fun j=>F (triB j)) (by omega) (fun j=>⟨centroid_raw_profile_nonneg _,SBi j⟩)
  have sF : SF≤(n:R)*(M*M) :=
    rbound f (fun j=>F (triF j)) (by omega) (fun j=>⟨centroid_raw_profile_nonneg _,SFi j⟩)
  have uN : (u:R)≤(n:R) := nat_real_le (by omega)
  have vN : (v:R)≤(n:R) := nat_real_le (by omega)
  have P0 : 0≤P := mul_nonneg (by grind) (mul_nonneg Q0
    (AwgnFieldProjection.finSum_nonneg _ (fun i=>mul_nonneg (α0 i) (centroid_raw_profile_nonneg _))))
  have Qb0 : 0≤Qb := mul_nonneg Q0 (centroid_raw_profile_nonneg _)
  have QbM : Qb≤Q*M := mul_le_mul_of_nonneg_left bnd Q0
  have D0 : 0≤D := by
    have U' := AwgnFieldProjection.finSum_le
      (fun i=>α i*dot (z (A i)) (z B)) (fun i=>K*α i) (fun i=>by
        have P := mul_le_mul_of_nonneg_left (upper i) (α0 i)
        grind only)
    rw [AwgnFieldProjection.finSum_scale,α1] at U' 
    have E : dot U (z B)=finSum (fun i=>α i*dot (z (A i)) (z B)) := by
      unfold U
      rw [dot_comm,dot_coordinates]
      simp only [dot_comm (z B)]
    dsimp [D]
    rw [E]
    grind only
  let la := s*s*P*((u:R)*LA)
  let lb := s*s*Qb*((v:R)*M)
  let sr := H*(s*s)*SB
  let sf := s*s*P*Qb*SF
  have la0 : 0≤la := mul_nonneg (mul_nonneg s2 P0) (mul_nonneg (nat_real_nonnegative u) a0)
  have lb0 : 0≤lb := mul_nonneg (mul_nonneg s2 Qb0) (mul_nonneg (nat_real_nonnegative v) M0)
  have sr0 : 0≤sr := mul_nonneg (mul_nonneg H0 s2)
    (AwgnFieldProjection.finSum_nonneg (fun j : Fin v=>F (triB j)*F (triB j)) (fun j=>mul_nonneg (centroid_raw_profile_nonneg _) (centroid_raw_profile_nonneg _)))
  have sf0 : 0≤sf := mul_nonneg (mul_nonneg (mul_nonneg s2 P0) Qb0)
    (AwgnFieldProjection.finSum_nonneg (fun j : Fin f=>F (triF j)*F (triF j)) (fun j=>mul_nonneg (centroid_raw_profile_nonneg _) (centroid_raw_profile_nonneg _)))
  have A' : la≤aa := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right uN a0) (mul_nonneg s2 P0)
  have B' : lb≤bb := by
    have U := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left QbM s2)
      (mul_nonneg (nat_real_nonnegative v) M0)
    exact le_trans U (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right vN M0)
      (mul_nonneg s2 (mul_nonneg Q0 M0)))
  have R' : sr≤rr := mul_le_mul_of_nonneg_left sB (mul_nonneg H0 s2)
  have F' : sf≤ff := by
    have U := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left QbM (mul_nonneg s2 P0))
      (AwgnFieldProjection.finSum_nonneg (fun j : Fin f=>F (triF j)*F (triF j)) (fun j=>mul_nonneg (centroid_raw_profile_nonneg _) (centroid_raw_profile_nonneg _)))
    exact le_trans U (mul_le_mul_of_nonneg_left sF (mul_nonneg (mul_nonneg s2 P0) (mul_nonneg Q0 M0)))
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
  change realAbs (dot U (z B)-dot (orthogonalResidual W hW U) (orthogonalResidual W hW (z B)))≤
    (S*la+2*lb*(S+G*la))*D+sf*(1+2*sr) at V'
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
