import AWGNEighthTwoMacroCompactDispatch

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent)

set_option maxHeartbeats 1700000 in
theorem triangle_singleton_two_plane_dispatch {h k : Nat}
    (E : Fin h→Fin (h+2)→R) (Ei : CoordinateIndependent E)
    (U P B : Nat→Fin (h+2)→R) (F : Nat→Fin k→Fin (h+2)→R)
    (w u : Nat→R) (A K : R) (p q : Fin (h+2)→R) (z : Fin k→Fin (h+2)→R)
    (A0 : 0≤A) (w0 : ∀ t,0≤w t) (u0 : ∀ t,0≤u t)
    (wl : RealConverges w A) (ul : RealConverges u 0)
    (pL : ∀ j,RealConverges (fun t=>w t*P t j) (p j))
    (qL : ∀ j,RealConverges (fun t=>u t*B t j) (q j))
    (zL : ∀ i j,RealConverges (fun t=>F t i j) (z i j))
    (pn : ∀ j,dot (E j) p=0) (qn : ∀ j,dot (E j) q=0) (zn : ∀ i j,dot (E j) (z i)=0)
    (pMass : A+coordSize p=1) (qpos : 0<dot q q)
    (UV : RelativeScoreTail (fun t=>dot (U t) (B t)) (fun t=>dot (P t) (B t)) K)
    (UF : ∀ i,RelativeScoreTail (fun t=>dot (U t) (F t i)) (fun t=>dot (P t) (F t i)) K)
    (BF : ∀ t i,dot (B t) (F t i)≤K) :
    HasTargetDotEdges k (fun t=>Fin.cases (U t) (F t)) ∨
    HasTargetDotEdges k F ∨
    (A=0 ∧ (∃ c:R,0<c ∧ ∀ j,p j= -(c*q j)) ∧ ∀ i,dot q (z i)=0) := by
  obtain ⟨D,pres,ind⟩ := fixed_normal_subspace_dot_compression E Ei
  have qF i : dot q (z i)≤0 :=
    projected_polar_from_diverging_anchor B (fun t=>F t i) u _ _ K u0 ul qL (zL i) (fun t=>BF t i)
  by_cases ap : 0<A
  · left
    let x := fun j=>p j/A
    have xL j := recovery_limit_when_weight_positive _ _ _ _ ap wl (pL j)
    have xe : x=(fun j=>(1/A)*p j) := by funext j;dsimp [x];grind only
    have xn i : dot (E i) x=0 := by rw [xe,dot_scale_right_real,pn,AwgnFieldToolkit.mul_zero]
    have qx : dot q x≤0 := compact_relative_polar_with_finite _ B P u K q x
      (relative_score_tail_swap _ _ _ _ _ UV) u0 ul qL xL
    let Z : Fin (k+1)→Fin (h+2)→R := Fin.cases x z
    have zN i : ∀ j,dot (E j) (Z i)=0 := Fin.cases xn zn i
    apply nonacute_from_polar_to_halfspace _ (fun i=>D (Z i)) (D q)
    · rwa [pres _ _ qn]
    · intro i;rw [pres _ _ qn];exact Fin.cases qx qF i
    · intro i j ne
      rw [pres _ _ (zN i)]
      exact bounded_insert_score_limits U P F x z K xL zL UF i j ne
  · have az : A=0 := by grind only
    have wZ : RealConverges w 0 := by simpa only [az] using wl
    have ppos : 0<dot p p := centroid_heavy_self_positive _
      (by simpa only [az,AwgnFieldToolkit.zero_add] using pMass)
    have pq : dot p q≤0 := normalized_relative_pair_score_nonpositive _ P B w u K 0 0 _ _
      UV w0 u0 wZ ul (by grind only) pL qL
    have pF i : dot p (z i)≤0 :=
      compact_relative_polar_with_finite _ P (fun t=>F t i) w K p (z i) (UF i) w0 wZ pL (zL i)
    let W : Fin 2→Fin (h+2)→R := Fin.cases p (fun _ : Fin 1=>q)
    have Wn i : ∀ j,dot (E j) (W i)=0 := Fin.cases pn (fun _=>qn) i
    by_cases Wi : CoordinateIndependent W
    · right;left
      apply two_independent_polar_directions_two_plane F (fun i=>D (z i)) (fun i=>D (W i)) (ind W Wn Wi)
      · intro i j ne
        rw [pres _ _ (Wn i)]
        revert ne
        refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
        · exact fun H=>False.elim (H rfl)
        · exact fun _=>pq
        · intro _;change dot q p≤0;rw [dot_comm];exact pq
        · exact fun H=>False.elim (H (congrArg Fin.succ (Subsingleton.elim i j)))
      · intro i j
        rw [pres _ _ (Wn i)]
        exact Fin.cases (pF j) (fun _=>qF j) i
      · intro i j _
        rw [pres _ _ (zn i)]
        exact limit_dot _ _ _ _ (zL i) (zL j)
    · right;right
      obtain ⟨_,a,b,ap,bp,L⟩ := dependent_nonacute_two_rays W
        (fun i=>Fin.cases ppos (fun _=>qpos) i) (by change dot q p≤0;rw [dot_comm];exact pq) Wi
      let c := b/a
      have cp : 0<c := by
        have T := AwgnFieldToolkit.mul_pos bp (inverse_positive_of_positive _ ap)
        unfold c;grind only
      have E : (fun j=>a*p j+b*q j)=(fun _=>0) := funext L
      refine ⟨az,⟨c,cp,fun j=>?_⟩,fun i=>?_⟩
      · have J := AwgnFieldToolkit.div_mul_cancel (a:=1) (show a≠0 by grind only)
        have K' := AwgnFieldToolkit.div_mul_cancel (a:=b) (show a≠0 by grind only)
        have Hj : a*p j+b*q j=0 := L j
        have Z' := congrArg (fun v:R=>(1/a)*v) Hj
        dsimp [c]
        grind only
      · have Z' := congrArg (fun y=>dot y (z i)) E
        rw [dot_add_left_real,dot_scale_left_real,dot_scale_left_real,dot_comm (fun _=>0),AwgnFieldProjection.dot_zero_right] at Z'
        have P' := pF i
        have Q' := qF i
        by_cases H : dot q (z i)=0
        · exact H
        · have J := AwgnFieldToolkit.mul_pos bp (show 0< -(dot q (z i)) by grind only)
          have K' := AwgnFieldToolkit.mul_nonneg (AwgnFieldToolkit.le_of_lt ap) (show 0≤ -(dot p (z i)) by grind only)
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
