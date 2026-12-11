import AWGNDivergentTwoPolarCone

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm dot_add_right)

private theorem dot_add_left {d : Nat} (x y z : Fin d→R) :
    dot (fun i=>x i+y i) z=dot x z+dot y z := by
  rw [dot_comm,dot_add_right,dot_comm z x,dot_comm z y]

/-- A dot-preserving change of coordinates also preserves a specified
three-vector dependence, even if linearity of the map is not given. -/
theorem three_vector_relation_of_gram {d j : Nat}
    (p q v : Fin d→R) (P Q V : Fin j→R) (a b : R)
    (pp : dot P P=dot p p) (qq : dot Q Q=dot q q) (vv : dot V V=dot v v)
    (pq : dot P Q=dot p q) (pv : dot P V=dot p v) (qv : dot Q V=dot q v)
    (E : ∀ i,V i= -(a*P i+b*Q i)) :
    ∀ i,v i= -(a*p i+b*q i) := by
  let sum := fun i=>v i+(a*p i+b*q i)
  let Sum := fun i=>V i+(a*P i+b*Q i)
  have zz : Sum=(fun _=>0) := by funext i; have H := E i; dsimp [Sum];grind only
  have D0 : dot Sum Sum=0 := by rw [zz,AwgnFieldProjection.dot_zero_right]
  have unfoldGram {n : Nat} (x y z : Fin n→R) :
      dot (fun i=>z i+(a*x i+b*y i)) (fun i=>z i+(a*x i+b*y i)) =
        dot z z+2*a*dot x z+2*b*dot y z+a*a*dot x x+2*a*b*dot x y+b*b*dot y y := by
    simp only [dot_add_left,dot_add_right,dot_scale_left_real,dot_scale_right_real,
      dot_comm z x,dot_comm z y,dot_comm y x]
    grind only
  change dot (fun i=>V i+(a*P i+b*Q i)) (fun i=>V i+(a*P i+b*Q i))=0 at D0
  rw [unfoldGram,pp,qq,vv,pq,pv,qv] at D0
  have ds : dot sum sum=0 := by
    change dot (fun i=>v i+(a*p i+b*q i)) (fun i=>v i+(a*p i+b*q i))=0
    rwa [unfoldGram]
  intro i
  have H := AwgnFieldProjection.dot_self_eq_zero sum ds i
  dsimp [sum] at H
  grind only

/-- Exact interior-or-orthogonal-boundary alternatives in the actual
common plane, expressed in the original ambient coordinates. -/
theorem common_plane_two_polar_cone_boundary {n : Nat}
    (e p q v : Fin (n+3)→R)
    (eh : ∀ i : Fin n,e (Fin.castAdd 3 i)=0) (ep : 0<dot e e)
    (ph : InCommonNormalPlane e p) (qh : InCommonNormalPlane e q) (vh : InCommonNormalPlane e v)
    (pq : dot p q≤0) (det : 0<dot p p*dot q q-dot p q*dot p q)
    (pv : dot p v≤0) (qv : dot q v≤0) (vP : 0<dot v v) :
    (∃ a b : R,0<a ∧ 0<b ∧ ∀ j,v j= -(a*p j+b*q j)) ∨
    (dot p q=0 ∧ ((∃ a:R,0<a ∧ ∀ j,v j= -(a*p j)) ∨
                   (∃ b:R,0<b ∧ ∀ j,v j= -(b*q j)))) := by
  obtain ⟨T,H⟩ := compress_fixed_common_normal_plane e eh ep
  have pq' := H p q ph qh
  have pp' := H p p ph ph
  have qq' := H q q qh qh
  have vv' := H v v vh vh
  have pv' := H p v ph vh
  have qv' := H q v qh vh
  have lift (a b : R) := three_vector_relation_of_gram p q v (T p) (T q) (T v) a b
    pp' qq' vv' pq' pv' qv'
  rcases planar_two_polar_cone_boundary (T p) (T q) (T v) (by rwa [pq'])
    (by rwa [pp',qq',pq']) (by rwa [pv']) (by rwa [qv']) (by rwa [vv']) with
    ⟨a,b,ap,bp,E⟩|⟨pq0,EA|EB⟩
  · exact Or.inl ⟨a,b,ap,bp,lift a b E⟩
  · obtain ⟨a,ap,E⟩ := EA
    have D := lift a 0 (fun j=>by rw [AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero];exact E j)
    exact Or.inr ⟨pq'.symm.trans pq0,Or.inl ⟨a,ap,fun j=>by simpa only [AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero] using D j⟩⟩
  · obtain ⟨b,bp,E⟩ := EB
    have D := lift 0 b (fun j=>by rw [AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add];exact E j)
    exact Or.inr ⟨pq'.symm.trans pq0,Or.inr ⟨b,bp,fun j=>by simpa only [AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.zero_add] using D j⟩⟩

private theorem cancel_positive_factor_local (m x : R) (mp : 0<m) (E : x*m=0) : x=0 := by
  by_cases H : x=0
  · exact H
  · by_cases S : 0<x
    · have B := AwgnFieldToolkit.mul_pos S mp
      grind only
    · have Z := AwgnFieldToolkit.mul_pos (show 0< -x by grind only) mp
      grind only

/-- In the strict interior, every common finite receiver polar is zero;
thus the physical finite-finite edges have limiting score zero. -/
theorem common_plane_interior_polar_receiver_zero {n : Nat}
    (e p q v z : Fin (n+3)→R)
    (eh : ∀ i : Fin n,e (Fin.castAdd 3 i)=0) (ep : 0<dot e e)
    (ph : InCommonNormalPlane e p) (qh : InCommonNormalPlane e q)
    (zh : InCommonNormalPlane e z)
    (det : 0<dot p p*dot q q-dot p q*dot p q)
    (a b : R) (ap : 0<a) (bp : 0<b) (E : ∀ j,v j= -(a*p j+b*q j))
    (pz : dot p z≤0) (qz : dot q z≤0) (vz : dot v z≤0) : z=(fun _=>0) := by
  have eq : v=(fun j=>(-a)*p j+(-b)*q j) := by
    funext j
    have H := E j
    grind only
  rw [eq,dot_add_left,dot_scale_left_real,dot_scale_left_real] at vz
  have nonA := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt ap) (show 0≤ -(dot p z) by grind only)
  have nonB := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt bp) (show 0≤ -(dot q z) by grind only)
  have P0 : dot p z=0 := by
    by_cases s : dot p z=0
    · exact s
    · have H := AwgnFieldToolkit.mul_pos ap (show 0< -(dot p z) by grind only)
      grind only
  have Q0 : dot q z=0 := by
    by_cases s : dot q z=0
    · exact s
    · have H := AwgnFieldToolkit.mul_pos bp (show 0< -(dot q z) by grind only)
      grind only
  obtain ⟨T,F⟩ := compress_fixed_common_normal_plane e eh ep
  let P := T p
  let Q := T q
  let Z := T z
  have T0 : dot P Z=0 := (F p z ph zh).trans P0
  have T1 : dot Q Z=0 := (F q z qh zh).trans Q0
  have Zn : dot Z Z=0 := by
    have dd : 0<dot P P*dot Q Q-dot P Q*dot P Q := by
      dsimp [P,Q]
      rwa [F p p ph ph,F q q qh qh,F p q ph qh]
    -- Matrix determinant in the coordinate plane.
    have gram (x y : Fin 2→R) : dot x y=x 0*y 0+x 1*y 1 := by
      unfold dot
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
      rw [AwgnFieldToolkit.add_zero]
      rfl
    rw [gram] at T0 T1
    simp only [gram] at dd
    let d := P 0*Q 1-P 1*Q 0
    have dd' : 0<d*d := by dsimp [d];grind only
    have e0 : d*Z 0=0 := by dsimp [d];grind only
    have e1 : d*Z 1=0 := by dsimp [d];grind only
    have p0 : Z 0=0 := by
      have H : Z 0*(d*d)=0 := by grind only
      exact cancel_positive_factor_local _ _ dd' H
    have p1 : Z 1=0 := by
      have H : Z 1*(d*d)=0 := by grind only
      exact cancel_positive_factor_local _ _ dd' H
    rw [gram,p0,p1]
    grind only
  have nz : dot z z=0 := (F z z zh zh).symm.trans Zn
  exact funext (AwgnFieldProjection.dot_self_eq_zero z nz)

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
