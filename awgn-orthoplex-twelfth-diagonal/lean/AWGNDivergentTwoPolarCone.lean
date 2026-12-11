import AWGNSingletonMixedNormalPlane

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates CoordinateIndependent)

private theorem cancel_positive_factor (m x : R) (mp : 0<m) (E : x*m=0) : x=0 := by
  by_cases H : x=0
  · exact H
  · by_cases S : 0<x
    · have B := AwgnFieldToolkit.mul_pos S mp
      grind only
    · have Z := AwgnFieldToolkit.mul_pos (show 0< -x by grind only) mp
      grind only

/-- In the antipolar cone of two independent nonacute rays, the negative
of every vector is a nonnegative combination of those rays. -/
theorem planar_nonacute_two_polar_cone (p q v : Fin 2→R)
    (pq : dot p q≤0) (det : 0<dot p p*dot q q-dot p q*dot p q)
    (pv : dot p v≤0) (qv : dot q v≤0) :
    ∃ a b : R,0≤a ∧ 0≤b ∧ ∀ j,v j= -(a*p j+b*q j) := by
  let X : Fin 2→Fin 2→R := Fin.cases p (fun _=>q)
  let P := dot p p
  let Q := dot q q
  let E := dot p q
  let D := P*Q-E*E
  have dp : 0<D := det
  have P0 : 0≤P := AwgnFieldProjection.dot_self_nonneg p
  have Q0 : 0≤Q := AwgnFieldProjection.dot_self_nonneg q
  have col (c : Fin 2→R) :
      coordinates X c=(fun j=>c 0*p j+c 1*q j) := by
    funext j
    unfold coordinates
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
    change c 0*p j+(c 1*q j+0)=_
    rw [AwgnFieldToolkit.add_zero]
  have dotP (c : Fin 2→R) : dot p (coordinates X c)=c 0*P+c 1*E := by
    rw [col,AwgnFieldProjection.dot_add_right,dot_scale_right_real,dot_scale_right_real]
  have dotQ (c : Fin 2→R) : dot q (coordinates X c)=c 0*E+c 1*Q := by
    rw [col,AwgnFieldProjection.dot_add_right,dot_scale_right_real,dot_scale_right_real,dot_comm q p]
  have ind : CoordinateIndependent X := by
    intro c h i
    have h' : coordinates X c=(fun _=>0) := funext h
    have a := dotP c
    have b := dotQ c
    rw [h',AwgnFieldProjection.dot_zero_right] at a b
    have c0 : c 0=0 := cancel_positive_factor D _ dp (by dsimp [D];grind only)
    have c1 : c 1=0 := cancel_positive_factor D _ dp (by dsimp [D];grind only)
    refine Fin.cases c0 (fun j=>?_) i
    have J : j.succ=(1:Fin 2) := Fin.ext (by change j.val+1=1;have K:=j.isLt;omega)
    rwa [J]
  let target : Fin 2→R := fun j=>(-1:R)*v j
  obtain ⟨c,hc⟩ := AwgnFieldProjection.basis_spans X ind target
  have cEq : coordinates X c=target := hc
  have a := dotP c
  have b := dotQ c
  rw [cEq] at a b
  unfold target at a b
  rw [dot_scale_right_real] at a b
  have m0 : 0≤c 0*D := by
    have a0 := AwgnFieldToolkit.mul_nonneg Q0 (show 0≤ -(dot p v) by grind only)
    have b0 := AwgnFieldToolkit.mul_nonneg (show 0≤ -E by exact (by dsimp [E];grind only))
      (show 0≤ -(dot q v) by grind only)
    have eq : c 0*D=Q*(c 0*P+c 1*E)-E*(c 0*E+c 1*Q) := by dsimp [D];grind only
    rw [eq,←a,←b]
    grind only
  have m1 : 0≤c 1*D := by
    have a0 := AwgnFieldToolkit.mul_nonneg P0 (show 0≤ -(dot q v) by grind only)
    have b0 := AwgnFieldToolkit.mul_nonneg (show 0≤ -E by exact (by dsimp [E];grind only))
      (show 0≤ -(dot p v) by grind only)
    have eq : c 1*D=P*(c 0*E+c 1*Q)-E*(c 0*P+c 1*E) := by dsimp [D];grind only
    rw [eq,←a,←b]
    grind only
  have nn (x : R) (xx : 0≤x*D) : 0≤x := by
    by_cases p : 0≤x
    · exact p
    · have J := AwgnFieldToolkit.mul_pos (show 0< -x by grind only) dp
      grind only
  refine ⟨c 0,c 1,nn _ m0,nn _ m1,fun j=>?_⟩
  have H := congrFun ((col c).symm.trans cEq) j
  change c 0*p j+c 1*q j=(-1:R)*v j at H
  grind only

/-- Boundary of the cone: any missing coefficient makes the macro
antipodal to the other polar, and forces the two outside rays orthogonal. -/
theorem planar_two_polar_cone_boundary (p q v : Fin 2→R)
    (pq : dot p q≤0) (det : 0<dot p p*dot q q-dot p q*dot p q)
    (pv : dot p v≤0) (qv : dot q v≤0) (vP : 0<dot v v) :
    (∃ a b : R,0<a ∧ 0<b ∧ ∀ j,v j= -(a*p j+b*q j)) ∨
    (dot p q=0 ∧ ((∃ a:R,0<a ∧ ∀ j,v j= -(a*p j)) ∨
                   (∃ b:R,0<b ∧ ∀ j,v j= -(b*q j)))) := by
  obtain ⟨a,b,a0,b0,J⟩ := planar_nonacute_two_polar_cone p q v pq det pv qv
  by_cases aP : 0<a
  · by_cases bP : 0<b
    · exact Or.inl ⟨a,b,aP,bP,J⟩
    · have bz : b=0 := by grind only
      have E : v=(fun j=>(-a)*p j) := by
        funext j
        have H := J j
        rw [bz,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] at H
        grind only
      rw [E,dot_scale_right_real,dot_comm q p] at qv
      have z : dot p q=0 := by
        by_cases H : dot p q=0
        · exact H
        · have Z := AwgnFieldToolkit.mul_pos aP (show 0< -(dot p q) by grind only)
          grind only
      exact Or.inr ⟨z,Or.inl ⟨a,aP,fun j=>by rw [E];grind only⟩⟩
  · have az : a=0 := by grind only
    have bP : 0<b := by
      by_cases H : 0<b
      · exact H
      · have bz : b=0 := by grind only
        have G : v=(fun _=>0) := by
          funext j
          have H := J j
          rw [az,bz,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] at H
          grind only
        rw [G,AwgnFieldProjection.dot_zero_right] at vP
        grind only
    have E : v=(fun j=>(-b)*q j) := by
      funext j
      have H := J j
      rw [az,AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add] at H
      grind only
    rw [E,dot_scale_right_real] at pv
    have z : dot p q=0 := by
      by_cases H : dot p q=0
      · exact H
      · have Z := AwgnFieldToolkit.mul_pos bP (show 0< -(dot p q) by grind only)
        grind only
    exact Or.inr ⟨z,Or.inr ⟨b,bP,fun j=>by rw [E];grind only⟩⟩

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
