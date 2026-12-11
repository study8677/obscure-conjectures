import AWGNPairPhysicalMatrix

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates dot_coordinates codeGram codeGram_kernel_iff CoordinateIndependent
  finSum finSum_swap finSum_scale finSum_sub finSum_add finSum_single matVec)

theorem axis_independence_from_small_profile {m d : Nat}
    (V : Fin m→Fin d→R) (N : Fin m→R) (c : R) (hc : 0≤c)
    (hN : ∀ i,0≤N i) (hSmall : c*finSum (fun j=>N j*N j)≤1/2)
    (hH : ∀ i j,realAbs (axisDefect V i j)≤c*N i*N j) :
    CoordinateIndependent V := by
  intro g hg i
  have eq l : g l=(0:R)+finSum (fun j=>axisDefect V l j*g j) := by
    have C := ((codeGram_kernel_iff V g).mpr hg) l
    change finSum (fun j=>dot (V l) (V j)*g j)=0 at C
    have E : (fun j=>axisDefect V l j*g j)=(fun j=>
        (if j=l then g l else 0)-dot (V l) (V j)*g j) := by
      funext j
      by_cases e : j=l
      · subst j; simp [axisDefect] <;> grind
      · simp [axisDefect,e,Ne.symm e] <;> grind
    rw [E,finSum_sub,finSum_single,C]
    grind
  have hh : ∀ j : Fin m,realAbs (0:R)≤0*N j := by
    intro j
    simp [realAbs] <;> grind
  have F := multiscale_solve_preserves_profile N g (fun _=>0) (axisDefect V) c 0
    hc (by grind) hN hSmall hH hh eq i
  have A := realAbs_bounds (g i)
  grind

theorem coordinates_mix_commute {r m d : Nat}
    (V : Fin m→Fin d→R) (Z : Fin r→Fin m→R) (w : Fin r→R) :
    coordinates V (coordinates Z w)=(coordinates (fun i=>coordinates V (Z i)) w) := by
  funext l
  unfold coordinates
  have A : (fun j=>finSum (fun i=>w i*Z i j)*V j l)=
      (fun j=>finSum (fun i=>w i*(Z i j*V j l))) := by
    funext j
    have H : (fun i=>w i*(Z i j*V j l))=(fun i=>V j l*(w i*Z i j)) := by
      funext i
      grind
    rw [H,finSum_scale]
    grind
  rw [A,finSum_swap]
  congr
  funext i
  rw [finSum_scale]

theorem coordinates_mix_sub {r d : Nat} (X Y : Fin r→Fin d→R) (w : Fin r→R) :
    (fun j=>coordinates X w j-coordinates Y w j)=
      coordinates (fun i j=>X i j-Y i j) w := by
  funext j
  unfold coordinates
  rw [←finSum_sub]
  congr
  funext i
  grind

theorem weighted_projection_coefficients {r m d : Nat} (V : Fin m→Fin d→R)
    (h : CoordinateIndependent V) (X : Fin r→Fin d→R) (w : Fin r→R) :
    projectionCoefficients V h (coordinates X w)=
      coordinates (fun i=>projectionCoefficients V h (X i)) w := by
  let F := fun i=>projectionCoefficients V h (X i)
  apply matVec_injective (codeGram V) (independent_gram_trivial V h)
  funext j
  rw [AwgnFieldProjection.codeGram_matVec,AwgnFieldProjection.codeGram_matVec]
  have solve : dot (V j) (coordinates V (projectionCoefficients V h (coordinates X w)))=
      dot (V j) (coordinates X w) := by
    have E := congrFun (linearSolve_spec (codeGram V) (independent_gram_trivial V h)
      (fun i=>dot (V i) (coordinates X w))) j
    change matVec (codeGram V) (projectionCoefficients V h (coordinates X w)) j=_ at E
    rwa [AwgnFieldProjection.codeGram_matVec] at E
  rw [solve]
  change dot (V j) (coordinates X w)=dot (V j) (coordinates V (coordinates F w))
  rw [coordinates_mix_commute,dot_coordinates,dot_coordinates]
  congr
  funext i
  have E := congrFun (linearSolve_spec (codeGram V) (independent_gram_trivial V h) (fun k=>dot (V k) (X i))) j
  change matVec (codeGram V) (F i) j=dot (V j) (X i) at E
  rw [AwgnFieldProjection.codeGram_matVec] at E
  rw [E]

theorem weighted_projection_residual_commute {r m d : Nat} (V : Fin m→Fin d→R)
    (h : CoordinateIndependent V) (X : Fin r→Fin d→R) (w : Fin r→R) :
    orthogonalResidual V h (coordinates X w)=coordinates (fun i=>orthogonalResidual V h (X i)) w := by
  unfold orthogonalResidual
  rw [weighted_projection_coefficients,coordinates_mix_commute,coordinates_mix_sub]

theorem weighted_source_profile {r m d : Nat} (V : Fin m→Fin d→R)
    (h : CoordinateIndependent V) (X : Fin r→Fin d→R) (w N0 : Fin r→R) (N : Fin m→R)
    (b c : R) (hb : 0≤b) (hc : 0≤c) (hw : ∀ i,0≤w i) (hN0 : ∀ i,0≤N0 i) (hN : ∀ j,0≤N j)
    (hH : ∀ i j,realAbs (axisDefect V i j)≤c*N i*N j)
    (hsmall : c*finSum (fun j=>N j*N j)≤1/2)
    (hprof : ∀ i j,realAbs (dot (X i) (V j))≤b*N0 i*N j) :
    ∀ j,
    realAbs (dot (coordinates X w) (V j))≤(b*finSum (fun i=>w i*N0 i))*N j ∧
    realAbs (projectionCoefficients V h (coordinates X w) j)≤2*(b*finSum (fun i=>w i*N0 i))*N j := by
  let U := finSum (fun i=>w i*N0 i)
  have hU : 0≤U := AwgnFieldProjection.finSum_nonneg _ (fun i=>AwgnFieldToolkit.mul_nonneg (hw i) (hN0 i))
  have B j : realAbs (dot (coordinates X w) (V j))≤(b*U)*N j := by
    rw [dot_comm,dot_coordinates]
    have p i : realAbs (w i*dot (V j) (X i))≤(b*N j)*(w i*N0 i) := by
      have W : realAbs (w i)≤w i := by unfold realAbs; simp [hw i]
      rw [dot_comm (V j)]
      have H := abs_product_of_caps (w i) (dot (X i) (V j)) (w i) (b*N0 i*N j) W (hprof i j)
      have M : w i*(b*N0 i*N j)=(b*N j)*(w i*N0 i) := by grind
      rwa [M] at H
    have C := abs_sum_of_caps _ _ p
    rw [finSum_scale] at C
    change _≤(b*N j)*U at C
    have F : (b*N j)*U=(b*U)*N j := by grind
    rwa [F] at C
  have H := multiscale_solve_preserves_profile N (projectionCoefficients V h (coordinates X w))
    (fun j=>dot (coordinates X w) (V j)) (axisDefect V) c (b*U) hc
    (AwgnFieldToolkit.mul_nonneg hb hU) hN hsmall hH B (projection_as_gram_solve V h (coordinates X w))
  exact fun j=>⟨B j,H j⟩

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
