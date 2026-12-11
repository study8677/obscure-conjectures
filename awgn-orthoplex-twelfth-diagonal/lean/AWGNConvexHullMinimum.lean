import AWGNFiniteConvexBisection
import AWGNRotatedNormalFrame
import AWGNPlanarFiniteSeparation
import AWGNSixthDiagonalReduction
import AWGNBoundedPhysicalFourthDiagonal

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum finSum_add finSum_scale finSum_nonneg basisVec)
open AwgnFieldToolkit (mul_nonneg mul_pos mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

def HasSimplexMass {m : Nat} (w : Fin m→R) : Prop := (∀ i,0≤w i) ∧ finSum w=1

theorem limit_centroid_coordinates {m d : Nat} (Y : Fin m→Fin d→R) (w : Nat→Fin m→R) (u : Fin m→R)
    (h : ∀ i,RealConverges (fun t=>w t i) (u i)) (j : Fin d) :
    RealConverges (fun t=>coordinates Y (w t) j) (coordinates Y u j) :=
  limit_finSum _ _ (fun i=>limit_mul _ _ _ _ (h i) (limit_const (Y i j)))

theorem simplex_minimum_dot_self_exists {m d : Nat} (Y : Fin m→Fin d→R) (i : Fin m) :
    ∃ w : Fin m→R,HasSimplexMass w ∧
      ∀ u : Fin m→R,HasSimplexMass u→dot (coordinates Y w) (coordinates Y w)≤dot (coordinates Y u) (coordinates Y u) := by
  let α := {w : Fin m→R // HasSimplexMass w}
  let f := fun w : α=>dot (coordinates Y w.val) (coordinates Y w.val)
  have hm : HasSimplexMass (basisVec (F:=R) i) := by
    unfold HasSimplexMass basisVec
    exact ⟨fun j=>by split <;> grind,AwgnFieldProjection.finSum_single _ _⟩
  let w₀ : α := ⟨basisVec i,hm⟩
  obtain ⟨a,lower,z,zL⟩ := approx_infimum_by_values f 0 (f w₀)
    (fun w=>AwgnFieldProjection.dot_self_nonneg _) ⟨w₀,AwgnFieldToolkit.le_refl⟩
  have box t i : -(1:R)≤(z t).val i ∧ (z t).val i≤1 := by
    have A := (z t).property.1 i
    have B := finite_sum_entry_le (z t).val (z t).property.1 i
    rw [(z t).property.2] at B
    exact ⟨by grind only,B⟩
  obtain ⟨σ,hσ,v,hv⟩ := unit_cube_sequential_compactness (fun t=>(z t).val) box
  have vp : HasSimplexMass v := by
    refine ⟨fun i=>limit_preserves_le _ _ _ _ (limit_const (0:R)) (hv i) ⟨0,fun t _=>(z (σ t)).property.1 i⟩,?_⟩
    have M := limit_finSum _ _ hv
    have J : (fun t=>finSum (z (σ t)).val)=fun _=>1 := funext (fun t=>(z (σ t)).property.2)
    rw [J] at M
    exact (limit_unique _ _ _ M (limit_const 1))
  have lc := limit_centroid_coordinates Y (fun t=>(z (σ t)).val) v hv
  have ld := limit_dot _ _ _ _ lc lc
  have LL := limit_along_strict_steps _ a zL σ hσ
  have eq : dot (coordinates Y v) (coordinates Y v)=a := limit_unique _ _ _ ld LL
  exact ⟨v,vp,fun u m=>by rw [eq];exact lower ⟨u,m⟩⟩

theorem simplex_minimum_supporting_direction {m d : Nat} (Y : Fin m→Fin d→R)
    (w : Fin m→R) (hw : HasSimplexMass w)
    (min : ∀ u : Fin m→R,HasSimplexMass u→dot (coordinates Y w) (coordinates Y w)≤dot (coordinates Y u) (coordinates Y u)) :
    let p := coordinates Y w
    ∀ i,dot p p≤dot p (Y i) := by
  intro p i
  by_cases h : dot p p≤dot p (Y i)
  · exact h
  · let r := fun j=>Y i j-p j
    let D := dot p p-dot p (Y i)
    let Q := dot r r
    have Dp : 0<D := by dsimp [D];grind only
    have Q0 : 0≤Q := AwgnFieldProjection.dot_self_nonneg _
    let U := 2*(Q+D)
    have Up : 0<U := by dsimp [U];grind only
    let a := D/U
    have aU : a*U=D := AwgnFieldToolkit.div_mul_cancel (by grind only)
    have ap : 0<a := by
      by_cases H : 0<a
      · exact H
      · have J := mul_nonneg (show 0≤ -a by grind only) (AwgnFieldToolkit.le_of_lt Up)
        grind only
    have a1 : a≤1 := by
      apply PlanarAux.planar_le_of_pos_mul_right Up
      rw [aU]
      dsimp [U];grind only
    have aQ : a*Q≤D := by
      have A := mul_le_mul_of_nonneg_left (show Q≤U by dsimp [U];grind only) (AwgnFieldToolkit.le_of_lt ap)
      rwa [aU] at A
    let v := fun j=> (1-a)*w j+a*basisVec (F:=R) i j
    have vv : HasSimplexMass v := by
      have B : ∀ j,0≤basisVec (F:=R) i j := fun j=>by unfold basisVec;split <;> grind
      refine ⟨fun j=>?_,?_⟩
      · have C := mul_nonneg (show 0≤1-a by grind only) (hw.1 j)
        have E := mul_nonneg (AwgnFieldToolkit.le_of_lt ap) (B j)
        dsimp [v];grind only
      · dsimp [v]
        rw [finSum_add,finSum_scale,finSum_scale,hw.2]
        have H : finSum (basisVec (F:=R) i)=1 := by unfold basisVec;rw [AwgnFieldProjection.finSum_single]
        rw [H]
        grind only
    have ret j : coordinates Y v j=p j+a*r j := by
      unfold coordinates
      have E : (fun k=>v k*Y k j)=(fun k=>(1-a)*(w k*Y k j)+a*(if k=i then Y i j else 0)) := by
        funext k
        by_cases h : k=i
        · subst k;simp only [v,basisVec,ite_true];grind only
        · simp only [v,basisVec,ite_eq_right h];grind only
      rw [E,finSum_add,finSum_scale,finSum_scale,AwgnFieldProjection.finSum_single]
      dsimp [p,r,coordinates]
      grind only
    have pr : dot p r= -D := by
      dsimp [r,D]
      rw [AwgnFieldProjection.dot_sub]
      grind only
    have identity : dot (coordinates Y v) (coordinates Y v)=dot p p-2*a*D+a*a*Q := by
      have E : coordinates Y v=vectorMix p r 1 a := by funext j;rw [ret];unfold vectorMix;grind only
      rw [E,vector_mix_dot,AwgnFieldProjection.dot_comm r p,pr]
      grind only
    have J := min v vv
    change dot p p≤_ at J
    rw [identity] at J
    have n := mul_pos ap Dp
    have k := mul_le_mul_of_nonneg_left aQ (AwgnFieldToolkit.le_of_lt ap)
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
