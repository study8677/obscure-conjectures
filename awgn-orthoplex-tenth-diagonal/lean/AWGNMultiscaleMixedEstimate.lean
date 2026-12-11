import AWGNMultiscaleTargetGroup

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum finSum_add finSum_le finSum_nonneg finSum_scale finSum_swap)

theorem profile_source_dot_bound {n : Nat}
    (N α E g b : Fin n→R) (P s L : R)
    (hE : ∀ i,0≤E i)
    (hP : 0≤P) (hs : 0≤s)
    (hbal : ∀ i,N i≤L*α i)
    (hg : ∀ i,realAbs (g i)≤P*s*N i) (hb : ∀ i,realAbs (b i)≤s*E i) :
    realAbs (finSum (fun i=>g i*b i))≤P*s*s*L*finSum (fun i=>α i*E i) := by
  have q i : realAbs (g i*b i)≤(P*s*s)*(N i*E i) := by
    have J := abs_product_of_caps (g i) (b i) (P*s*N i) (s*E i) (hg i) (hb i)
    have K : (P*s*N i)*(s*E i)=(P*s*s)*(N i*E i) := by grind
    rwa [K] at J
  have H := abs_sum_of_caps _ _ q
  rw [finSum_scale] at H
  have J : finSum (fun i=>N i*E i)≤L*finSum (fun i=>α i*E i) := by
    have E0 i : N i*E i≤L*(α i*E i) := by
      have K := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (hbal i) (hE i)
      grind
    have T := finSum_le _ _ E0
    rwa [finSum_scale] at T
  have M := AwgnFieldToolkit.mul_le_mul_of_nonneg_left J
    (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg hP hs) hs)
  have W : (P*s*s)*(L*finSum (fun i=>α i*E i))=P*s*s*L*finSum (fun i=>α i*E i) := by grind
  rw [W] at M
  exact AwgnFieldToolkit.le_trans H M

theorem profile_finite_dot_bound {n : Nat}
    (N g b : Fin n→R) (P Q s : R)
    (hg : ∀ i,realAbs (g i)≤P*s*N i) (hb : ∀ i,realAbs (b i)≤Q*s*N i) :
    realAbs (finSum (fun i=>g i*b i))≤P*Q*s*s*finSum (fun i=>N i*N i) := by
  have q i : realAbs (g i*b i)≤(P*Q*s*s)*(N i*N i) := by
    have J := abs_product_of_caps (g i) (b i) (P*s*N i) (Q*s*N i) (hg i) (hb i)
    have K : (P*s*N i)*(Q*s*N i)=(P*Q*s*s)*(N i*N i) := by grind
    rwa [K] at J
  have H := abs_sum_of_caps _ _ q
  rwa [finSum_scale] at H

/-- The right block row equation retains the individual pair deficit rather
than substituting a global maximum score. -/
theorem mixed_target_row_of_block_equation {a b f : Nat}
    (NA : Fin a→R) (NB : Fin b→R) (NF : Fin f→R)
    (α : Fin a→R) (D : Fin a→Fin b→R)
    (gA : Fin a→R) (gB rhs : Fin b→R) (gF : Fin f→R)
    (BA : Fin b→Fin a→R) (BB : Fin b→Fin b→R) (BF : Fin b→Fin f→R)
    (s P C L : R)
    (hs : 0≤s) (hP : 0≤P) (hbal : ∀ i,NA i≤L*α i)
    (hD : ∀ i j,0≤D i j)
    (hA : ∀ i,realAbs (gA i)≤P*s*NA i)
    (hF : ∀ i,realAbs (gF i)≤P*s*NF i)
    (hBA : ∀ j i,realAbs (BA j i)≤s*s*D i j)
    (hBB : ∀ j i,realAbs (BB j i)≤C*s*s*NB j*NB i)
    (hBF : ∀ j i,realAbs (BF j i)≤C*s*s*NB j*NF i)
    (hrhs : ∀ j,realAbs (rhs j)≤s*finSum (fun i=>α i*D i j))
    (eq : ∀ j,gB j=rhs j+finSum (fun i=>BA j i*gA i)+finSum (fun i=>BB j i*gB i)+
      finSum (fun i=>BF j i*gF i)) :
    ∀ j,realAbs (gB j)≤
       (s+P*s*s*s*L)*finSum (fun i=>α i*D i j)+
       (C*P*s*s*s*finSum (fun i=>NF i*NF i))*NB j+
       (C*s*s)*NB j*weightedMagnitude NB gB := by
  intro j
  let E := finSum (fun i=>α i*D i j)
  have A : realAbs (finSum (fun i=>BA j i*gA i))≤(P*s*s*s*L)*E := by
    have p i : realAbs (BA j i*gA i)≤(P*s*s*s*L)*(α i*D i j) := by
      have H := abs_product_of_caps (BA j i) (gA i) (s*s*D i j) (P*s*NA i)
        (hBA j i) (hA i)
      have q := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (hbal i)
        (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg
          (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.mul_nonneg hP hs) hs) hs) (hD i j))
      grind
    have H := abs_sum_of_caps _ _ p
    rwa [finSum_scale] at H
  have B : realAbs (finSum (fun i=>BB j i*gB i))≤(C*s*s)*NB j*weightedMagnitude NB gB := by
    have p i : realAbs (BB j i*gB i)≤((C*s*s)*NB j)*(NB i*realAbs (gB i)) := by
      have H := abs_product_of_caps (BB j i) (gB i) _ _ (hBB j i) AwgnFieldToolkit.le_refl
      have F : (C*s*s*NB j*NB i)*realAbs (gB i)=((C*s*s)*NB j)*(NB i*realAbs (gB i)) := by grind
      rwa [F] at H
    have H := abs_sum_of_caps _ _ p
    rwa [finSum_scale] at H
  have F : realAbs (finSum (fun i=>BF j i*gF i))≤
      (C*P*s*s*s*finSum (fun i=>NF i*NF i))*NB j := by
    have p i : realAbs (BF j i*gF i)≤(C*P*s*s*s*NB j)*(NF i*NF i) := by
      have H := abs_product_of_caps (BF j i) (gF i) _ _ (hBF j i) (hF i)
      have Q : (C*s*s*NB j*NF i)*(P*s*NF i)=(C*P*s*s*s*NB j)*(NF i*NF i) := by grind
      rwa [Q] at H
    have H := abs_sum_of_caps _ _ p
    rw [finSum_scale] at H
    grind
  have U := hrhs j
  have I := realAbs_bounds (rhs j)
  have J := realAbs_bounds (finSum (fun i=>BA j i*gA i))
  have L₀ := realAbs_bounds (finSum (fun i=>BB j i*gB i))
  have M := realAbs_bounds (finSum (fun i=>BF j i*gF i))
  apply multiscale_abs_of_box
  rw [eq j]
  change -((s+P*s*s*s*L)*E+(C*P*s*s*s*finSum (fun i=>NF i*NF i))*NB j+
    (C*s*s)*NB j*weightedMagnitude NB gB)≤_ ∧ _
  constructor <;> grind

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
