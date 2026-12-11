import AWGNIndependentFrame
import AWGNMovingComplement
import AWGNFiniteEnergyEmbedding
import AWGNSingletonDeletionEnergy

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates
  coordinates codeGram finSum CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt le_trans mul_nonneg mul_pos mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

theorem compression_of_normal_unit_family {p d m : Nat}
    (W : Fin p→Fin (p+d)→R) (wi : CoordinateIndependent W)
    (X : Fin m→Fin (p+d)→R) (hx : ∀ i j,dot (W i) (X j)=0) :
    ∃ Y : Fin m→Fin d→R,∀ i j,dot (Y i) (Y j)=dot (X i) (X j) := by
  obtain ⟨B,bu,bo,bs⟩ := orthonormal_rows_in_independent_span W wi
  obtain ⟨F,Fe⟩ := orthonormal_axes_can_be_canonical B bu bo
  let Y := fun (i : Fin m) (j : Fin d)=>F.run (X i) (Fin.natAdd p j)
  have zero i j : F.run (X j) (Fin.castAdd d i)=0 := by
    have E := F.dot_preserve (X j) (B i)
    rw [Fe i,basis_dot] at E
    obtain ⟨c,hc⟩ := bs i
    rw [E,hc,dot_coordinates]
    have H l : dot (X j) (W l)=0 := by rw [dot_comm];exact hx _ _
    simp only [H,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]
  refine ⟨Y,fun i j=>?_⟩
  have E := F.dot_preserve (X i) (X j)
  unfold dot at E
  rw [AwgnFieldProjection.finSum_partition] at E
  simpa only [zero,AwgnFieldToolkit.zero_mul,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.zero_add,Y,dot] using E

theorem normalized_regular_score_bound (p x y K e : R)
    (p0 : 1/2≤p) (p1 : p≤1) (he : 0≤e) (K0 : 0≤K)
    (pq : 1-e≤p) (hx : x≤K) (h : p*y≤x+e) :
    y≤x+2*(K+1)*e := by
  by_cases y0 : y≤0
  · have B := mul_le_mul_of_nonneg_left p1 (show 0≤ -y by grind only)
    have E := mul_nonneg (show 0≤2*(K+1)-1 by grind only) he
    grind only
  · have yb : y≤2*(K+e) := by
      have H := mul_le_mul_of_nonneg_right p0 (show 0≤y by grind only)
      grind only
    by_cases small : e≤1/2
    · have P := mul_le_mul_of_nonneg_right pq (show 0≤y by grind only)
      have Q := mul_le_mul_of_nonneg_left yb he
      have S := mul_nonneg (show 0≤1-2*e by grind only) he
      -- e+2*(K+e)*e≤2*(K+1)*e for e≤1/2.
      grind only
    · have p' := mul_le_mul_of_nonneg_right p0 (show 0≤y by grind only)
      have s := mul_nonneg (show 0≤2*e-1 by grind only) K0
      have H : y≤2*x+2*e := by grind only
      grind only

set_option maxHeartbeats 3500000 in
/-- Project a whole independent, asymptotically orthogonal regular frame
at once. The score error is one-sided, so unbounded negative scores
are not required to converge or be bounded below. -/
theorem remove_independent_regular_frame {p d m f : Nat}
    (X : Nat→Fin m→Fin (p+d)→R) (V : Fin m→Fin (p+d)→R)
    (xl : ∀ i j,RealConverges (fun t=>X t i j) (V i j))
    (unit : ∀ t i,dot (X t i) (X t i)=1) (vl : ∀ i,dot (V i) (V i)=1)
    (τ : Fin p→Fin m) (ι : Fin f→Fin m)
    (τi : ∀ i j,τ i=τ j→i=j) (ιi : ∀ i j,ι i=ι j→i=j)
    (dis : ∀ i j,τ i≠ι j)
    (ind : CoordinateIndependent (fun i=>V (τ i)))
    (off : ∀ i j,i≠j→dot (V (τ i)) (V (τ j))≤0)
    (orth : ∀ i j,dot (V (τ i)) (V (ι j))=0)
    (s : Nat→R) (sp : ∀ t,0<s t) (K : R) (K0 : 0≤K)
    (cap : ∀ t i j,i≠j→s t*dot (X t i) (X t j)≤K)
    (e : R) (ep : 0<e) (es : e≤1/2) :
    ∃ N,∀ t,N≤t→∃ Y : Fin f→Fin d→R,
      (∀ i,dot (Y i) (Y i)=1) ∧
      ∀ i j,i≠j→s t*dot (Y i) (Y j)≤s t*dot (X t (ι i)) (X t (ι j))+2*(K+1)*e := by
  classical
  let W := fun t i=>X t (τ i)
  let W0 := fun i=>V (τ i)
  let A := fun (i : Fin f) t=>movingResidual W (fun t=>X t (ι i)) t
  let Rn := fun t (i : Fin f)=>dot (A i t) (A i t)
  have Al i j : RealConverges (fun t=>A i t j) (V (ι i) j) :=
    moving_residual_limit W W0 (fun t=>X t (ι i)) (V (ι i)) ind (fun i=>xl (τ i)) (xl _) (fun j=>orth j i) j
  have RL i : RealConverges (fun t=>Rn t i) 1 := by
    have H := limit_dot _ _ _ _ (Al i) (Al i)
    rw [vl] at H
    exact H
  have Bi i j : EventuallyAboveSmall (fun t=>s t*(dot (X t (ι i)) (X t (ι j))-dot (A i t) (A j t))) := by
    have l i j : RealConverges (fun t=>dot (W t i) (X t (ι j))) 0 := by
      have H := limit_dot _ _ _ _ (xl (τ i)) (xl (ι j))
      rwa [orth] at H
    exact moving_projection_error_vanishes W W0 (fun t=>X t (ι i)) (fun t=>X t (ι j)) s K ind
      (fun i=>xl (τ i)) off (fun k=>l k i) (fun k=>l k j) K0 sp
      (fun t i j h=>cap t _ _ (fun z=>h (τi _ _ z))) (fun t k=>⟨cap t _ _ (dis k i),cap t _ _ (dis k j)⟩)
  have lower i : ∃ N,∀ t,N≤t→1-e≤Rn t i := by
    obtain ⟨N,H⟩ := RL i e ep
    exact ⟨N,fun t ht=>by have J:=H t ht;grind only⟩
  obtain ⟨I,Il⟩ := general_finite_common_tail (fun t i=>1-e≤Rn t i) lower
  obtain ⟨J,Jl⟩ := general_finite_common_tail (fun t i=>∀ j,
      -e≤s t*(dot (X t (ι i)) (X t (ι j))-dot (A i t) (A j t)))
    (fun i=>general_finite_common_tail (fun t j=>-e≤s t*(dot (X t (ι i)) (X t (ι j))-dot (A i t) (A j t)))
      (fun j=>Bi i j e ep))
  obtain ⟨N,Ni⟩ := moving_independent_eventually W W0 ind (fun i=>xl (τ i))
  obtain ⟨H,Ho⟩ := moving_residual_eventually_orthogonal W W0 ind (fun i=>xl (τ i))
  refine ⟨I+J+N+H,fun t late=>?_⟩
  have Wt := Ni t (by omega)
  have normal i j : dot (W t i) (A j t)=0 := Ho t (by omega) _ i
  have upper i : Rn t i≤1 := by
    let P := fun j=>coordinates (W t) (AwgnFieldProjection.matVec (eventualInverse (fun u=>codeGram (W u)) t)
      (fun k=>dot (W t k) (X t (ι i)))) j
    have e1 : (fun j=>A i t j+P j)=X t (ι i) := by
      funext j
      change (X t (ι i) j-P j)+P j=X t (ι i) j
      grind only
    have e2 : dot (A i t) P=0 := by
      unfold P
      rw [dot_coordinates]
      have h j : dot (A i t) (W t j)=0 := by rw [dot_comm];exact normal _ _
      simp only [h,AwgnFieldToolkit.mul_zero,AwgnFieldProjection.finSum_zero]
    have E := unit t (ι i)
    rw [←e1,dot_add_left_real,AwgnFieldProjection.dot_add_right,AwgnFieldProjection.dot_add_right,e2,dot_comm P,e2] at E
    have Pp := AwgnFieldProjection.dot_self_nonneg P
    change dot (A i t) (A i t)≤1
    grind only
  have ext i : ∃ a:R,0≤a ∧ a*a=Rn t i :=
    nonnegative_real_is_square _ (AwgnFieldProjection.dot_self_nonneg _)
  let a i := Classical.choose (ext i)
  have ab i : 0≤a i ∧ a i*a i=Rn t i := Classical.choose_spec (ext i)
  have normU i : a i≤1 := by
    by_cases h : a i≤1
    · exact h
    · have hP := mul_pos (show 0<a i-1 by grind only) (show 0<a i+1 by grind only)
      have k := (ab i).2
      have u:=upper i
      grind only
  have normL i : 1-e≤a i := by
    have mul := mul_nonneg (ab i).1 (show 0≤1-a i by have u:=normU i;grind only)
    have l := Il t (by omega) i
    have k := (ab i).2
    grind only
  have half i j : 1-e≤a i*a j := by
    -- The product of the norms is at least the smaller squared norm.
    by_cases h : a i≤a j
    · exact le_trans (by rw [(ab i).2];exact Il t (by omega) i)
        (mul_le_mul_of_nonneg_left h (ab i).1)
    · have Q := mul_le_mul_of_nonneg_right (show a j≤a i by grind only) (ab j).1
      exact le_trans (by rw [(ab j).2];exact Il t (by omega) j) Q
  let B : Fin f→Fin (p+d)→R := fun i j=>A i t j/a i
  have ap i : 0<a i := by have h:=normL i;grind only
  have eq i : (fun j=>a i*B i j)=A i t := by
    funext j
    have C := AwgnFieldToolkit.div_mul_cancel (a:=A i t j) (show a i≠0 by have h:=ap i;grind only)
    dsimp [B]
    grind only
  have dE i j : dot (A i t) (A j t)=(a i*a j)*dot (B i) (B j) := by
    rw [←eq i,←eq j,dot_scale_left_real,dot_scale_right_real]
    grind only
  have bu i : dot (B i) (B i)=1 := by
    have H := dE i i
    change Rn t i=(a i*a i)*dot (B i) (B i) at H
    have eq := (ab i).2
    have dp := mul_pos (ap i) (ap i)
    have ip := AwgnFieldToolkit.div_mul_cancel (a:=1) (show a i*a i≠0 by grind only)
    have Q := congrArg (fun r:R=>(1/(a i*a i))*r) H
    grind only
  have bn i j : dot (W t i) (B j)=0 := by
    have H:=normal i j
    rw [←eq j,dot_scale_right_real] at H
    have ip := AwgnFieldToolkit.div_mul_cancel (a:=1) (show a j≠0 by have h:=ap j;grind only)
    have G := congrArg (fun r:R=>(1/a j)*r) H
    grind only
  obtain ⟨Y,Yeq⟩ := compression_of_normal_unit_family (W t) Wt B bn
  refine ⟨Y,fun i=>(Yeq i i).trans (bu i),fun i j ne=>?_⟩
  rw [Yeq]
  apply normalized_regular_score_bound (a i*a j) _ _ K e
  · have H := half i j
    grind only
  · have A := mul_le_mul_of_nonneg_right (normU i) (ab j).1
    have B := normU j
    grind only
  · exact le_of_lt ep
  · exact K0
  · exact half i j
  · exact cap t _ _ (fun h=>ne (ιi _ _ h))
  · have H := Jl t (by omega) i j
    rw [dE] at H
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
