import AWGNDependentPairRelation
import AWGNProjectionVanishing
import AWGNSecondReferencePhysicalLimits
import AWGNStereographicUpper

namespace AwgnCompletion
open AwgnFieldProjection (dot dot_comm dot_coordinates CoordinateIndependent coordinates finSum)
local notation "R" => RatCompletion

set_option maxHeartbeats 1100000 in
/-- An antipodal relation within a normalized dependent pair transfers
back to the original Gram-preserving, positively scaled vectors. -/
theorem labelled_two_ray_opposite_geometry {d e : Nat}
    (A : Fin 2→Fin d→R) (a : Fin 2→Fin e→R) (ua : Fin 2→R)
    (uap : ∀ i,0<ua i)
    (aa : ∀ i j,dot (A i) (A j)=(ua i*ua j)*dot (a i) (a j))
    (unitA : ∀ i,dot (a i) (a i)=1) (aN : dot (a 1) (a 0)≤0) (aDep : ¬CoordinateIndependent a) :
    dot (A 1) (A 0)<0 ∧ ∃ c:R,0<c ∧ ∀ j,A 1 j= -(c*A 0 j) := by
  have pa i : 0<dot (a i) (a i) := by rw [unitA];grind only
  obtain ⟨_,q,r,qp,rp,dep⟩ := dependent_nonacute_two_rays a pa aN aDep
  let c := q/r
  have cr : c*r=q := AwgnFieldToolkit.div_mul_cancel (show r≠0 by grind only)
  have cp : 0<c := by
    by_cases H : 0<c
    · exact H
    · have W := AwgnFieldToolkit.mul_nonneg (show 0≤ -c by grind only) (AwgnFieldToolkit.le_of_lt rp)
      grind only
  have ca : a 1=(fun j=>(-c)*a 0 j) := by
    funext j
    have E := dep j
    by_cases H : a 1 j=(-c)*a 0 j
    · exact H
    · by_cases G : 0<a 1 j+c*a 0 j
      · have H' := AwgnFieldToolkit.mul_pos rp G
        grind only
      · have G' : 0< -(a 1 j+c*a 0 j) := by grind only
        have H' := AwgnFieldToolkit.mul_pos rp G'
        grind only
  let C := c*ua 1/ua 0
  have CX : C*ua 0=c*ua 1 := AwgnFieldToolkit.div_mul_cancel (show ua 0≠0 by have G:=uap 0;grind only)
  have CP : 0<C := by
    have U := AwgnFieldToolkit.mul_pos cp (uap 1)
    by_cases H : 0<C
    · exact H
    · have Q := AwgnFieldToolkit.mul_nonneg (show 0≤ -C by grind only) (AwgnFieldToolkit.le_of_lt (uap 0))
      grind only
  have A00 : dot (A 0) (A 0)=ua 0*ua 0 := by rw [aa,unitA];grind only
  have A10 : dot (A 1) (A 0)= -(C*dot (A 0) (A 0)) := by
    rw [aa,ca,dot_scale_left_real,unitA,A00]
    grind only
  have A11 : dot (A 1) (A 1)=C*C*dot (A 0) (A 0) := by
    rw [aa,ca,dot_scale_left_real,dot_scale_right_real,unitA,A00]
    have J := congrArg (fun u:R=>u*(C*ua 0)) CX
    rw [CX] at J
    have J' := congrArg (fun u:R=>u*(c*ua 1)) CX
    grind only
  have R0 : dot (fun j=>A 1 j+C*A 0 j) (fun j=>A 1 j+C*A 0 j)=0 := by
    rw [dot_add_left_real,AwgnFieldProjection.dot_add_right,AwgnFieldProjection.dot_add_right,
      dot_scale_right_real,dot_scale_left_real,dot_scale_left_real,dot_scale_right_real,
      dot_comm (A 0) (A 1),A10,A11]
    grind only
  have Arel j : A 1 j= -(C*A 0 j) := by
    have G := AwgnFieldProjection.dot_self_eq_zero _ R0 j
    grind only
  refine ⟨?_,C,CP,Arel⟩
  have ap : 0<dot (A 0) (A 0) := by rw [A00];exact AwgnFieldToolkit.mul_pos (uap 0) (uap 0)
  have H := AwgnFieldToolkit.mul_pos CP ap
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
