import AWGNDegenerateClippedReceivers
import AWGNRotatedFrameCrossAssembly

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot finSum finSum_scale)

theorem weighted_normal_scalar_profile_bound {m d : Nat}
    (Y : Fin m→Fin d→R) (F : Fin d→R) (α N : Fin m→R) (M : R)
    (hα : ∀ i,0≤α i) (h : ∀ i,realAbs (dot (Y i) F)≤M*N i) :
    realAbs (dot (AwgnFieldProjection.coordinates Y α) F)≤M*finSum (fun i=>α i*N i) := by
  rw [dot_weighted_vector_eq_sum]
  have Q (i : Fin m) : realAbs (α i*dot (Y i) F)≤M*(α i*N i) := by
    rw [site_abs_mul_nonnegative _ _ (hα i)]
    have G := AwgnFieldToolkit.mul_le_mul_of_nonneg_left (h i) (hα i)
    grind
  have H := abs_sum_of_caps _ _ Q
  rwa [finSum_scale] at H

theorem normalized_line_ratio_deficit_bound {d : Nat}
    (A B F : Fin d→R) (ρ w n q S c : R)
    (hw : 0<w) (hn : 0≤n) (hq : 0<q)
    (Fc : ∀ j,F j=w*B j) (Ac : ∀ j,A j=ρ*B j)
    (Fpos : q≤dot F F) (Wn : w*n≤S)
    (AF : realAbs (dot A F)≤c) :
    q*(realAbs ρ*n)≤S*c := by
  have E : dot F F=w*dot B F := by
    calc
      _ = dot (fun j=>w*B j) F := congrArg (fun u=>dot u F) (funext Fc)
      _ = _ := dot_scale_left_real _ _ _
  have G : dot A F=ρ*dot B F := by
    calc
      _ = dot (fun j=>ρ*B j) F := congrArg (fun u=>dot u F) (funext Ac)
      _ = _ := dot_scale_left_real _ _ _
  have Dpos : 0≤dot B F := by
    by_cases H : 0≤dot B F
    · exact H
    · have M := AwgnFieldToolkit.mul_pos hw (show 0< -dot B F by grind)
      grind
  have X : realAbs (dot A F)=dot B F*realAbs ρ := by
    rw [G,show ρ*dot B F=dot B F*ρ by grind,site_abs_mul_nonnegative _ _ Dpos]
  have bound := AwgnFieldToolkit.mul_le_mul_of_nonneg_right Fpos
    (AwgnFieldToolkit.mul_nonneg (realAbs_bounds ρ).1 hn)
  have C : 0≤c := AwgnFieldToolkit.le_trans (realAbs_bounds (dot A F)).1 AF
  have D := AwgnFieldToolkit.mul_le_mul_of_nonneg_right Wn C
  have P := AwgnFieldToolkit.mul_le_mul_of_nonneg_left AF (AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt hw) hn)
  rw [X] at P
  have Eq : dot F F*(realAbs ρ*n)=w*n*(dot B F*realAbs ρ) := by rw [E];grind
  rw [Eq] at bound
  exact AwgnFieldToolkit.le_trans bound (AwgnFieldToolkit.le_trans P D)

theorem weighted_scalar_tail_profile_bound {m : Nat}
    (w N x : Nat→Fin m→R) (u v : Fin m→R)
    (hw : ∀ t i,0<w t i)
    (hN : ∀ i,RealConverges (fun t=>w t i*N t i) (u i)) (hu : ∀ i,0<u i)
    (hX : ∀ i,RealConverges (fun t=>w t i*x t i) (v i)) :
    ∃ M:R,0≤M ∧ ∃ J,∀ t,J≤t→∀ i,realAbs (x t i)≤M*N t i := by
  obtain ⟨lo,up,lo0,_,J,H⟩ := positive_sequence_family_boxes (fun t i=>w t i*N t i) u hN hu
  let C := fun i=>realAbs (v i)+2
  have Cp i : 0<C i := by have P:=(realAbs_bounds (v i)).1;dsimp [C];grind
  have Hl i : RealConverges (fun t=>C i+w t i*x t i) (C i+v i) :=
    limit_add _ _ _ _ (limit_const (C i)) (hX i)
  have HP i : 0<C i+v i := by
    have G := (realAbs_bounds (v i)).2.1
    dsimp [C];grind
  have Hm i : RealConverges (fun t=>C i-w t i*x t i) (C i-v i) :=
    limit_sub _ _ _ _ (limit_const (C i)) (hX i)
  have HMP i : 0<C i-v i := by
    have G := (realAbs_bounds (v i)).2.2
    dsimp [C];grind
  obtain ⟨_,M₁,_,M₁0,J1,P₁⟩ := positive_sequence_family_boxes _ _ Hl HP
  obtain ⟨_,M₂,_,M₂0,J2,P₂⟩ := positive_sequence_family_boxes _ _ Hm HMP
  let M := (M₁+M₂)/lo
  have div0 := AwgnFieldToolkit.mul_pos (show 0<M₁+M₂ by grind) (inverse_positive_of_positive _ lo0)
  have EM : M*lo=M₁+M₂ := AwgnFieldToolkit.div_mul_cancel (by grind)
  refine ⟨M,by dsimp [M];grind,J+J1+J2,fun t ht i=>?_⟩
  have P := (P₁ t (by omega) i).2
  have Q := (P₂ t (by omega) i).2
  have HB := (H t (by omega) i).1
  have HO : 0≤M := by dsimp [M];grind
  have e : realAbs (w t i*x t i)≤M₁+M₂ := multiscale_abs_of_box _ _ ⟨by have A:=Cp i;grind,by have A:=Cp i;grind⟩
  rw [site_abs_mul_nonnegative _ _ (AwgnFieldToolkit.le_of_lt (hw t i))] at e
  have L := AwgnFieldToolkit.mul_le_mul_of_nonneg_left HB HO
  by_cases G : realAbs (x t i)≤M*N t i
  · exact G
  · have F := AwgnFieldToolkit.mul_pos (hw t i) (show 0<realAbs (x t i)-M*N t i by grind)
    grind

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
