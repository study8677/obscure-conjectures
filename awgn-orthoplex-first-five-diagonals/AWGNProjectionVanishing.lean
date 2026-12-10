import AWGNClippedInverse

namespace AwgnCompletion
open AwgnFieldProjection (codeGram coordinates CoordinateIndependent codeGram_quadratic
  dot dot_comm dot_coordinates dot_self_eq_zero dot_self_nonneg matVec finSum finSum_scale)
local notation "R" => RatCompletion

theorem independent_gram_positive {m d : Nat} (V : Fin m→Fin d→R)
    (hV : CoordinateIndependent V) (c : Fin m→R) (hc : ∃ i,c i≠0) :
    0<dot c (matVec (codeGram V) c) := by
  change 0<AwgnFieldProjection.bilateral (codeGram V) c c
  rw [codeGram_quadratic]
  have H := dot_self_nonneg (coordinates V c)
  by_cases e : dot (coordinates V c) (coordinates V c)=0
  · obtain ⟨i,hi⟩ := hc
    exact False.elim (hi (hV c (dot_self_eq_zero _ e) i))
  · grind

theorem realAbs_limit_zero (x : Nat→R) (h : RealConverges x 0) :
    RealConverges (fun t=>realAbs (x t)) 0 := by
  intro ε hε
  obtain ⟨N,hN⟩ := h ε hε
  refine ⟨N,fun t ht=>?_⟩
  have H := hN t ht
  dsimp only at H ⊢
  unfold realAbs
  split <;> grind

def EventuallyAboveSmall (f : Nat→R) : Prop :=
  ∀ ε:R,0<ε → ∃ N,∀ t,N≤t → -ε≤f t

theorem eventually_above_sum {n : Nat} (f : Nat→Fin n→R)
    (hf : ∀ i,EventuallyAboveSmall (fun t=>f t i)) :
    EventuallyAboveSmall (fun t=>finSum (f t)) := by
  induction n with
  | zero =>
    intro ε he
    refine ⟨0,fun t _=>?_⟩
    dsimp only
    rw [AwgnFieldProjection.finSum_zero_size]
    grind
  | succ n ih =>
    intro ε he
    have h : 0<ε/2 := by grind
    obtain ⟨N,hN⟩ := hf 0 (ε/2) h
    obtain ⟨J,hJ⟩ := ih (fun t i=>f t i.succ) (fun i=>hf i.succ) (ε/2) h
    refine ⟨max N J,fun t ht=>?_⟩
    dsimp only
    rw [AwgnFieldProjection.finSum_succ]
    have H := hN t (Nat.le_trans (Nat.le_max_left N J) ht)
    have Q := hJ t (Nat.le_trans (Nat.le_max_right N J) ht)
    dsimp only at H Q
    grind

theorem projected_correction_term_vanishes (s a u v : Nat→R) (B C D : R)
    (hB : 0≤B) (hC : 0≤C) (hD : 0≤D)
    (hs : ∀ t,0<s t) (hu : RealConverges u 0) (hv : RealConverges v 0)
    (hsc : ∀ t,s t*u t≤C ∧ s t*v t≤C)
    (ha : ∃ N,∀ t,N≤t → a t≤B ∧ -D≤s t*a t) :
    EventuallyAboveSmall (fun t=>s t*a t*u t*v t) := by
  let d : Nat→R := fun t=>realAbs (u t)+realAbs (v t)
  have hd0 : RealConverges d 0 := by
    have H := limit_add _ _ _ _ (realAbs_limit_zero u hu) (realAbs_limit_zero v hv)
    rwa [show (0:R)+0=0 by grind] at H
  have hd t : 0≤d t ∧ -d t≤u t ∧ u t≤d t ∧ -d t≤v t ∧ v t≤d t := by
    obtain ⟨U0,U1,U2⟩ := realAbs_bounds (u t)
    obtain ⟨V0,V1,V2⟩ := realAbs_bounds (v t)
    dsimp [d]
    grind
  let L : Nat→R := fun t=> -(B*(C*d t))-D*(d t*d t)
  have hL : RealConverges L 0 := by
    have hc := limit_mul (fun _=>C) d C 0 (limit_const C) hd0
    have hb := limit_mul (fun _=>B) _ B (C*0) (limit_const B) hc
    have hq := limit_mul d d 0 0 hd0 hd0
    have hd := limit_mul (fun _=>D) _ D (0*0) (limit_const D) hq
    have hl := limit_sub _ _ _ _ (limit_neg _ _ hb) hd
    rwa [show -(B*(C*0))-D*(0*0)=0 by grind] at hl
  obtain ⟨N,hN⟩ := ha
  intro ε hε
  obtain ⟨J,hJ⟩ := hL ε hε
  refine ⟨max N J,fun t ht=>?_⟩
  obtain ⟨d0,du1,du2,dv1,dv2⟩ := hd t
  obtain ⟨us,vs⟩ := hsc t
  obtain ⟨aB,aD⟩ := hN t (Nat.le_trans (Nat.le_max_left N J) ht)
  have H := projection_entry_lower (s t) (u t) (v t) (a t) (d t) C B D
    (hs t) d0 hC hB hD ⟨du1,du2⟩ ⟨dv1,dv2⟩ us vs aB aD
  have Q := hJ t (Nat.le_trans (Nat.le_max_right N J) ht)
  change L t≤s t*a t*u t*v t at H
  dsimp only at Q ⊢
  grind

noncomputable def movingResidual {m d : Nat} (V : Nat→Fin m→Fin d→R)
    (x : Nat→Fin d→R) (t : Nat) : Fin d→R :=
  let A := fun t=>codeGram (V t)
  let c := matVec (eventualInverse A t) (fun i=>dot (V t i) (x t))
  fun j=>x t j-coordinates (V t) c j

theorem moving_projection_error_vanishes {m d : Nat} (V : Nat→Fin m→Fin d→R)
    (V0 : Fin m→Fin d→R) (x y : Nat→Fin d→R) (s : Nat→R) (C : R)
    (h0 : CoordinateIndependent V0)
    (hV : ∀ i j,RealConverges (fun t=>V t i j) (V0 i j))
    (hz : ∀ i j,i≠j→codeGram V0 i j≤0)
    (hx : ∀ i,RealConverges (fun t=>dot (V t i) (x t)) 0)
    (hy : ∀ i,RealConverges (fun t=>dot (V t i) (y t)) 0)
    (hC : 0≤C) (hs : ∀ t,0<s t)
    (hGram : ∀ t i j,i≠j → s t*codeGram (V t) i j≤C)
    (hCross : ∀ t i,s t*dot (V t i) (x t)≤C ∧ s t*dot (V t i) (y t)≤C) :
    EventuallyAboveSmall (fun t=>s t*(dot (x t) (y t) -
      dot (movingResidual V x t) (movingResidual V y t))) := by
  let A := fun t=>codeGram (V t)
  let A0 := codeGram V0
  have hA : ∀ i j,RealConverges (fun t=>A t i j) (A0 i j) :=
    fun i j=>limit_dot _ _ _ _ (hV i) (hV j)
  have hk := independent_gram_trivial V0 h0
  obtain ⟨N0,hN0⟩ := limit_invertibility_stable A A0 (matrixInverse A0 hk) hA
    (matrix_inverse_left A0 hk)
  obtain ⟨D,hD,N1,hN1⟩ := stable_z_inverse_scaled_nonnegative A A0 s C hk hA
    (independent_gram_positive V0 h0) hz hC (fun t=>AwgnFieldToolkit.le_of_lt (hs t)) hGram
  obtain ⟨B,hB,N2,hN2⟩ := eventual_inverse_uniform_box A A0 hk hA
  let u := fun t i=>dot (V t i) (x t)
  let v := fun t i=>dot (V t i) (y t)
  let f : Nat→Fin m→Fin m→R := fun t i j=>s t*eventualInverse A t i j*u t i*v t j
  have hf i j : EventuallyAboveSmall (fun t=>f t i j) := by
    apply projected_correction_term_vanishes _ _ _ _ B C D
      (AwgnFieldToolkit.le_of_lt hB) hC hD hs (hx i) (hy j)
    · exact fun t=>⟨(hCross t i).1,(hCross t j).2⟩
    · exact ⟨N1+N2,fun t ht=>⟨(hN2 t (by omega) i j).2,hN1 t (by omega) i j⟩⟩
  have hsum := eventually_above_sum (fun t i=>finSum (fun j=>f t i j))
    (fun i=>eventually_above_sum (fun t j=>f t i j) (hf i))
  intro ε hε
  obtain ⟨N3,hN3⟩ := hsum ε hε
  refine ⟨N0+N3,fun t ht=>?_⟩
  have H : TrivialKernel (A t) := hN0 t (by omega)
  have hI : CoordinateIndependent (V t) :=
    fun c hc=>H c ((AwgnFieldProjection.codeGram_kernel_iff (V t) c).mpr hc)
  have hEq (z : Nat→Fin d→R) : movingResidual V z t=orthogonalResidual (V t) hI (z t) := by
    unfold movingResidual orthogonalResidual
    dsimp only
    have Q : matVec (eventualInverse A t) (fun i=>dot (V t i) (z t)) =
        projectionCoefficients (V t) hI (z t) := by
      rw [eventual_inverse_eq A t H]
      apply matVec_injective (A t) H
      rw [matrix_inverse_right]
      exact (linearSolve_spec _ _ _).symm
    rw [Q]
  have hCorr :
      s t*(dot (x t) (y t)-dot (movingResidual V x t) (movingResidual V y t)) =
      finSum (fun i=>finSum (fun j=>f t i j)) := by
    have E := orthogonal_residual_pair (V t) hI (x t) (y t)
    rw [←hEq x,←hEq y] at E
    have G : dot (x t) (y t)-dot (movingResidual V x t) (movingResidual V y t) =
        dot (x t) (coordinates (V t) (projectionCoefficients (V t) hI (y t))) := by grind
    change s t*(dot (x t) (y t)-dot (movingResidual V x t) (movingResidual V y t))=_
    rw [G,dot_coordinates]
    have invEq : projectionCoefficients (V t) hI (y t) =
        matVec (eventualInverse A t) (v t) := by
      rw [eventual_inverse_eq A t H]
      apply matVec_injective (A t) H
      rw [matrix_inverse_right]
      exact linearSolve_spec _ _ _
    rw [invEq,←finSum_scale]
    congr
    funext i
    rw [dot_comm (x t),show dot (V t i) (x t)=u t i from rfl]
    unfold matVec
    have X : s t*((finSum (fun j=>eventualInverse A t i j*v t j))*u t i) =
        (s t*u t i)*finSum (fun j=>eventualInverse A t i j*v t j) := by grind
    rw [X,←finSum_scale]
    congr
    funext j
    unfold f
    grind
  change -ε≤s t*(dot (x t) (y t)-dot (movingResidual V x t) (movingResidual V y t))
  rw [hCorr]
  exact hN3 t (by omega)

theorem moving_residual_limit {m d : Nat} (V : Nat→Fin m→Fin d→R)
    (V0 : Fin m→Fin d→R) (x : Nat→Fin d→R) (x0 : Fin d→R)
    (h0 : CoordinateIndependent V0)
    (hV : ∀ i j,RealConverges (fun t=>V t i j) (V0 i j))
    (hx : ∀ j,RealConverges (fun t=>x t j) (x0 j))
    (horth : ∀ i,dot (V0 i) x0=0) :
    ∀ j,RealConverges (fun t=>movingResidual V x t j) (x0 j) := by
  let A := fun t=>codeGram (V t)
  let A0 := codeGram V0
  let p := fun t i=>dot (V t i) (x t)
  let c := fun t=>matVec (eventualInverse A t) (p t)
  have hA : ∀ i j,RealConverges (fun t=>A t i j) (A0 i j) :=
    fun i j=>limit_dot _ _ _ _ (hV i) (hV j)
  have hp i : RealConverges (fun t=>p t i) 0 := by
    rw [←horth i]
    exact limit_dot _ _ _ _ (hV i) hx
  have hc i : RealConverges (fun t=>c t i) 0 := by
    have H := limit_matVec (eventualInverse A) p
      (matrixInverse A0 (independent_gram_trivial V0 h0)) (fun _=>0)
      (limit_eventual_inverse A A0 (independent_gram_trivial V0 h0) hA) hp i
    simpa only [c,matVec,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero] using H
  intro j
  have hco := limit_finSum (fun t i=>c t i*V t i j) (fun i=>0*V0 i j)
    (fun i=>limit_mul _ _ _ _ (hc i) (hV i j))
  have H := limit_sub _ _ _ _ (hx j) hco
  simp only [AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero] at H
  rwa [show x0 j-0=x0 j by grind] at H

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
