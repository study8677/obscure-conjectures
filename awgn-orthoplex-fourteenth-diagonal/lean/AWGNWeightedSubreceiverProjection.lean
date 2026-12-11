import AWGNWeightedTwoGroupsBudget

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm finSum finSum_scale finSum_nonneg coordinates CoordinateIndependent)
open AwgnFieldToolkit (mul_nonneg le_trans)

/-- Geometric correction for two groups of centroids, after the frame
rows have been ordered by source, target, and bounded remainder.
Block-to-row maps are not required to be one to one. -/
theorem owned_geometric_subweight_projection {a b u v f d : Nat}
    (E : Fin ((u+v)+f)→Fin d→R) (hE : CoordinateIndependent E)
    (X : Fin a→Fin d→R) (Y : Fin b→Fin d→R)
    (ρ : Fin u→Fin a) (σ : Fin v→Fin b)
    (N : Fin ((u+v)+f)→R) (NX : Fin a→R) (NY : Fin b→R)
    (α : Fin a→R) (β θ : Fin b→R) (D : Fin a→Fin b→R)
    (s g h w LA LB : R)
    (s0 : 0≤s) (g0 : 0≤g) (h0 : 0≤h) (w0 : 0≤w) (la0 : 0≤LA) (lb0 : 0≤LB)
    (N0 : ∀ i,0≤N i) (X0 : ∀ i,0≤NX i) (Y0 : ∀ i,0≤NY i)
    (α0 : ∀ i,0≤α i) (β0 : ∀ i,0≤β i) (θ0 : ∀ i,0≤θ i) (θb : ∀ i,θ i≤β i) (D0 : ∀ i j,0≤D i j)
    (aBal : ∀ i,N (triA i)≤LA*α (ρ i)) (bBal : ∀ j,N (triB j)≤LB*β (σ j))
    (small : h*finSum (fun i=>N i*N i)≤1/2)
    (coarse : ∀ i j,realAbs (axisDefect E i j)≤h*N i*N j)
    (xcoarse : ∀ i j,realAbs (dot (X i) (E j))≤w*NX i*N j)
    (ycoarse : ∀ i j,realAbs (dot (Y i) (E j))≤w*NY i*N j)
    (xsharp : ∀ i j,realAbs (dot (X i) (E (triB j)))≤s*D i (σ j))
    (ysharp : ∀ i j,realAbs (dot (Y j) (E (triA i)))≤s*D (ρ i) j)
    (gsharp : ∀ i j,realAbs (axisDefect E (triB j) (triA i))≤g*D (ρ i) (σ j)) :
    let A := coordinates X α
    let B := coordinates Y θ
    let p := 2*(w*finSum (fun i=>α i*NX i))
    let q := w*finSum (fun j=>β j*NY j)
    let Rgap := finSum (fun j=>β j*finSum (fun i=>α i*D i j))
    let SB := finSum (fun j=>N (triB j)*N (triB j))
    let SF := finSum (fun j=>N (triF j)*N (triF j))
    realAbs (dot A B-dot (orthogonalResidual E hE A) (orthogonalResidual E hE B))≤
      (s*p)*((u:R)*LA)*Rgap+
      2*q*((s+(g*p)*((u:R)*LA))*((v:R)*LB)*Rgap+(h*p*SF)*SB)+p*q*SF := by
  intro A B p q Rgap SB SF
  let x := projectionCoefficients E hE A
  let y := fun i=>dot B (E i)
  let rhs := fun i=>dot A (E i)
  have p0 : 0≤p := mul_nonneg (by grind only) (mul_nonneg w0
    (finSum_nonneg _ (fun i=>mul_nonneg (α0 i) (X0 i))))
  have q0 : 0≤q := mul_nonneg w0 (finSum_nonneg _ (fun i=>mul_nonneg (β0 i) (Y0 i)))
  have xp i : realAbs (x i)≤p*N i :=
    (weighted_source_profile E hE X α NX N w h w0 h0 α0 X0 N0 coarse small xcoarse i).2
  have yp i : realAbs (y i)≤q*N i := by
    have P := (weighted_source_profile E hE Y θ NY N w h w0 h0 θ0 Y0 N0 coarse small ycoarse i).1
    have S := AwgnFieldProjection.finSum_le
      (fun j=>θ j*NY j) (fun j=>β j*NY j)
      (fun j=>AwgnFieldToolkit.mul_le_mul_of_nonneg_right (θb j) (Y0 j))
    exact le_trans P (AwgnFieldToolkit.mul_le_mul_of_nonneg_right
      (AwgnFieldToolkit.mul_le_mul_of_nonneg_left S w0) (N0 i))
  have bx j : realAbs (rhs (triB j))≤s*finSum (fun i=>α i*D i (σ j)) := by
    dsimp [rhs,A]
    rw [dot_comm,AwgnFieldProjection.dot_coordinates]
    have F i : realAbs (α i*dot (E (triB j)) (X i))≤s*(α i*D i (σ j)) := by
      rw [dot_comm]
      have J := abs_product_of_caps (α i) (dot (X i) (E (triB j))) (α i) (s*D i (σ j))
        (by unfold realAbs; rw [ite_eq_left (α0 i)]; exact AwgnFieldToolkit.le_refl) (xsharp i j)
      have Z : α i*(s*D i (σ j))=s*(α i*D i (σ j)) := by grind only
      rwa [Z] at J
    have H := abs_sum_of_caps _ _ F
    rwa [finSum_scale] at H
  have ay i : realAbs (y (triA i))≤s*finSum (fun j=>β j*D (ρ i) j) := by
    dsimp [y,B]
    rw [dot_comm,AwgnFieldProjection.dot_coordinates]
    have F j : realAbs (θ j*dot (E (triA i)) (Y j))≤s*(β j*D (ρ i) j) := by
      rw [dot_comm]
      have J := abs_product_of_caps (θ j) (dot (Y j) (E (triA i))) (θ j) (s*D (ρ i) j)
        (by unfold realAbs; rw [ite_eq_left (θ0 j)]; exact AwgnFieldToolkit.le_refl) (ysharp i j)
      apply le_trans J
      have P := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (θb j) (mul_nonneg s0 (D0 (ρ i) j))
      grind only
    have H := abs_sum_of_caps _ _ F
    rwa [finSum_scale] at H
  have eq j := projection_as_gram_solve E hE A (triB j)
  simp only [finSum_three_blocks] at eq
  have smB : h*SB≤1/2 := by
    rw [finSum_three_blocks] at small
    have Q := finSum_nonneg (fun i=>N (triA i)*N (triA i)) (fun i=>mul_nonneg (N0 _) (N0 _))
    have S := finSum_nonneg (fun i=>N (triF i)*N (triF i)) (fun i=>mul_nonneg (N0 _) (N0 _))
    have P : 0≤h*finSum (fun i=>N (triA i)*N (triA i)) := mul_nonneg h0 Q
    have Z : 0≤h*finSum (fun i=>N (triF i)*N (triF i)) := mul_nonneg h0 S
    dsimp [SB]
    grind only
  have budget := owned_gram_mixed_correction ρ σ (fun i=>N (triA i)) (fun j=>N (triB j))
    (fun k=>N (triF k)) α β D (fun i=>x (triA i)) (fun i=>y (triA i))
    (fun j=>x (triB j)) (fun j=>y (triB j)) (fun j=>rhs (triB j))
    (fun k=>x (triF k)) (fun k=>y (triF k))
    (fun j i=>axisDefect E (triB j) (triA i)) (fun j i=>axisDefect E (triB j) (triB i))
    (fun j i=>axisDefect E (triB j) (triF i))
    s g h p q LA LB s0 g0 h0 p0 q0 la0 lb0 (fun _=>N0 _) α0 β0 D0
    aBal bBal smB (fun _=>xp _) (fun _=>xp _) ay (fun _=>yp _) (fun _=>yp _) bx
    (fun j i=>gsharp i j) (fun _ _=>coarse _ _) (fun _ _=>coarse _ _)
    (fun j=>by
      have H := eq j
      change x (triB j)=rhs (triB j)+_ at H
      grind only)
  rw [projection_as_pair_score_correction,finSum_three_blocks]
  exact budget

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
