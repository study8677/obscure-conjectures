import AWGNFourDimensionalMixedSelectors
import AWGNFixedNormalCompressionGeneral
import AWGNDependentPairRelation
import AWGNRescaledOpposingDeficit

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm CoordinateIndependent)
open AwgnFieldToolkit (le_of_lt mul_pos div_mul_cancel)

set_option maxHeartbeats 3800000 in
theorem mixed_pair_singleton_compact_route_four {h n : Nat}
    (E : Fin h→Fin (h+3)→R) (Ei : CoordinateIndependent E)
    (U P S : Nat→Fin (h+3)→R) (F : Nat→Fin n→Fin (h+3)→R)
    (w u a : Nat→R) (K W : R) (v q : Fin (h+3)→R) (z : Fin n→Fin (h+3)→R)
    (W0 : 0≤W) (wl : RealConverges w W) (ul : RealConverges u 0)
    (w0 : ∀ t,0≤w t) (u0 : ∀ t,0≤u t) (a0 : ∀ t,0≤a t) (al : RealConverges a 0)
    (vL : ∀ j,RealConverges (fun t=>w t*P t j) (v j))
    (qL : ∀ j,RealConverges (fun t=>u t*S t j) (q j))
    (fL : ∀ i j,RealConverges (fun t=>F t i j) (z i j))
    (vn : ∀ i,dot (E i) v=0) (qn : ∀ i,dot (E i) q=0) (zn : ∀ i j,dot (E j) (z i)=0)
    (qp : 0<dot q q) (mass : W+coordSize v=1) (pol : ∀ i,dot q (z i)≤0)
    (S_cap : ∀ t,dot (U t) (S t)≤K) (F_cap : ∀ t i,dot (U t) (F t i)≤K)
    (S_err : ∀ t,realAbs (dot (U t) (S t)-dot (P t) (S t))≤a t*(K-dot (U t) (S t)))
    (F_err : ∀ t i,realAbs (dot (U t) (F t i)-dot (P t) (F t i))≤a t*(K-dot (U t) (F t i))) :
    TargetMacroLimitEdges (n-1) U F ∨
      (W=0 ∧ ∃ c:R,0<c ∧ (∀ j,v j= -(c*q j)) ∧ (∀ i,dot q (z i)=0) ∧
        RealConverges (fun t=>w t*u t*(K-dot (U t) (S t))) (c*dot q q)) := by
  have pq : dot v q≤0 := compact_polar_from_relative_scores U P S w u a K W 0 v q
    wl ul (by grind only) w0 u0 al vL qL S_cap S_err
  obtain ⟨D,preserve,inj⟩ := fixed_normal_subspace_dot_compression E Ei
  by_cases wp : 0<W
  · left
    let x := fun j=>v j/W
    have xL j := recovery_limit_when_weight_positive _ _ _ _ wp wl (vL j)
    have xe : x=(fun j=>(1/W)*v j) := by
      funext j
      have H := div_mul_cancel (a:=v j) (show W≠0 by grind only)
      have J := div_mul_cancel (a:=1) (show W≠0 by grind only)
      dsimp [x]
      grind only
    have xn i : dot (E i) x=0 := by rw [xe,dot_scale_right_real,vn,AwgnFieldToolkit.mul_zero]
    have px : dot q x≤0 := by
      rw [xe,dot_scale_right_real,dot_comm q]
      have J := AwgnFieldToolkit.mul_le_mul_of_nonneg_left pq (le_of_lt (inverse_positive_of_positive _ wp))
      grind only
    let q' := fun j=>(-1:R)*q j
    have q'n i : dot (E i) q'=0 := by unfold q';rw [dot_scale_right_real,qn,AwgnFieldToolkit.mul_zero]
    have q'p : 0<dot (D q') (D q') := by
      rw [preserve _ _ q'n]
      unfold q'
      rw [dot_scale_left_real,dot_scale_right_real]
      grind only
    let G : Fin (n+1)→Fin (h+3)→R := Fin.cases x z
    have gn i : ∀ j,dot (E j) (G i)=0 := Fin.cases xn zn i
    have gl i : dot q (G i)≤0 := Fin.cases px pol i
    have qpz i : 0≤dot q' (G i) := by
      unfold q'
      rw [dot_scale_left_real]
      have L := gl i
      grind only
    exact bounded_macro_three_space_halfspace_selector U F x z (D q') q'p
      (fun i=>D (G i)) (fun i j=>preserve _ _ (gn i))
      (fun i=>by rw [preserve _ _ q'n];exact qpz i) fL
      (fun i=>raw_score_limit_of_projected K _ al (limit_const 0) a0 (fun _=>AwgnFieldToolkit.le_refl)
        (fun t=>F_cap t i) (limit_dot _ _ _ _ xL (fL i))
        (fun t=>by rw [AwgnFieldToolkit.add_zero];exact F_err t i))
  · have wZ : W=0 := by grind only
    have wL : RealConverges w 0 := by simpa only [wZ] using wl
    have vp := centroid_heavy_self_positive v (by simpa only [wZ,AwgnFieldToolkit.zero_add] using mass)
    have vz i : dot v (z i)≤0 :=
      compact_polar_from_relative_scores U P (fun t=>F t i) w (fun _=>1) a K 0 1 v (z i)
        wL (limit_const 1) (by grind only) w0 (fun _=>by grind only) al vL
        (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using fL i j) (fun t=>F_cap t i) (fun t=>F_err t i)
    let Z : Fin 2→Fin (h+3)→R := Fin.cases q (fun _ : Fin 1=>v)
    have Zpol i j : dot (Z i) (z j)≤0 := Fin.cases (pol j) (fun _=>vz j) i
    have Znorm i : ∀ j,dot (E j) (Z i)=0 := Fin.cases qn (fun _=>vn) i
    have Znon i : 0<dot (Z i) (Z i) := Fin.cases qp (fun _=>vp) i
    have Zoff i j : i≠j→dot (Z i) (Z j)≤0 := by
      refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
      · exact fun h=>False.elim (h rfl)
      · intro _
        change dot q v≤0
        rw [dot_comm]
        exact pq
      · exact fun _=>pq
      · exact fun h=>False.elim (h (congrArg Fin.succ (Subsingleton.elim i j)))
    by_cases zi : CoordinateIndependent Z
    · exact Or.inl (divergent_macro_two_polar_three_space_selector U F z (fun i=>D (z i))
        (fun i j=>preserve _ _ (zn i)) fL (fun i=>D (Z i)) (inj Z Znorm zi)
        (fun i j ne=>by rw [preserve _ _ (Znorm i)];exact Zoff i j ne)
        (fun i j=>by rw [preserve _ _ (Znorm i)];exact Zpol i j))
    · right
      obtain ⟨_,aa,b,ap,bp,dep⟩ := dependent_nonacute_two_rays Z Znon pq zi
      let c := aa/b
      have cp : 0<c := (dual_positive_quantities_nonzero _ _ ap bp).2.2.2
      have E j : v j= -(c*q j) := by
        have r := dep j
        change aa*q j+b*v j=0 at r
        have D := div_mul_cancel (a:=aa) (show b≠0 by grind only)
        have J := div_mul_cancel (a:=1) (show b≠0 by grind only)
        have L := congrArg (fun u : R=>u*(1/b)) r
        dsimp [c]
        grind only
      have ort i : dot q (z i)=0 := by
        have Rv := vz i
        have ex : v=(fun j=>(-c)*q j) := by funext j;rw [E];grind only
        rw [ex,dot_scale_left_real] at Rv
        have Q := pol i
        by_cases eq : dot q (z i)=0
        · exact eq
        · have H := mul_pos cp (show 0< -(dot q (z i)) by grind only)
          grind only
      exact ⟨wZ,c,cp,E,ort,opposing_macro_deficit_product_limit U P S w u a K c q wL ul w0 u0 al a0
        (fun j=>by simpa only [E] using vL j) qL S_cap S_err⟩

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
