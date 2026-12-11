import AWGNPhysicalOppositePairCompact
import AWGNFourInteriorPhysicalUtilities
import AWGNCommonPlaneTwoPolarBoundary
import AWGNResidualAntipodalDirection

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm basisVec)
open AwgnBisection (StrictSteps)

/-- Nonzero polar vectors on the same limiting normal line are antipodal. -/
theorem common_normal_line_antipodal {n : Nat}
    (e q v p : Fin (n+3)→R)
    (eh : ∀ i : Fin n,e (Fin.castAdd 3 i)=0) (ep : 0<dot e e)
    (qh : InCommonNormalPlane e q) (qp : 0<dot q q)
    (vh : InCommonNormalPlane e v) (ph : InCommonNormalPlane e p)
    (qv : dot q v=0) (q0 : dot q p=0)
    (vp : 0<dot v v) (pp : 0<dot p p) (cross : dot v p≤0) :
    ∃ c:R,0<c ∧ ∀ j,v j= -(c*p j) := by
  obtain ⟨C,H⟩ := compress_fixed_common_normal_plane e eh ep
  obtain ⟨F,J⟩ := exact_hyperplane_compression (C q) (by rwa [H q q qh qh])
  have W (x y : Fin (n+3)→R) (xh : InCommonNormalPlane e x) (yh : InCommonNormalPlane e y)
      (qx : dot q x=0) (qy : dot q y=0) : dot x y=F (C x) 0*F (C y) 0 := by
    have G := J (C x) (C y) (by rwa [H q x qh xh]) (by rwa [H q y qh yh])
    rw [H x y xh yh] at G
    unfold dot at G
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at G
    exact G.symm
  have low : dot p p*dot v v-dot p v*dot p v≤0 := by rw [W p p ph ph q0 q0,W v v vh vh qv qv,W p v ph vh q0 qv];grind only
  exact degenerate_nonacute_nonzero_is_antipodal p v pp vp cross low

set_option maxHeartbeats 1700000 in
/-- After a second physical balance, the exterior heavy polar selects
the remaining line. Either all k+1 finite scores are nonnegative, or
the second macro points opposite that exterior polar and every finite
receiver limit is exactly zero. -/
theorem second_macro_exterior_polar_compact {n k : Nat}
    (U P Re Rq H : Nat→Fin (n+3)→R) (F : Nat→Fin k→Fin (n+3)→R)
    (W Y : Nat→Fin n→Fin (n+3)→R)
    (W0 Y0 : Fin n→Fin (n+3)→R) (g : Nat→Fin n→R) (gL : Fin n→R)
    (a b u : Nat→R) (K : R) (own : Fin n→Prop)
    (Rot : FixedOrthogonalMap (n+3)) (e q x : Fin (n+3)→R) (z : Fin k→Fin (n+3)→R)
    (rot : ∀ i,Rot.run (W0 i)=basisVec (Fin.castAdd 3 i))
    (WL : ∀ i j,RealConverges (fun t=>W t i j) (W0 i j))
    (al : RealConverges a 0) (a0 : ∀ t,0≤a t) (b0 : ∀ t,0≤b t)
    (own0 : ∀ t i,own i→dot (W t i) (P t)=0)
    (gp : ∀ t i,¬own i→0<g t i)
    (gl : ∀ i,¬own i→RealConverges (fun t=>g t i) (gL i))
    (bl : ∀ i,¬own i→RealConverges (fun t=>b t/g t i) 0)
    (YL : ∀ i,¬own i→∀ j,RealConverges (fun t=>g t i*Y t i j) (Y0 i j))
    (cap : ∀ t i,¬own i→dot (U t) (Y t i)≤K)
    (err : ∀ t i,¬own i→realAbs (dot (U t) (Y t i)-dot (P t) (Y t i))≤a t*(K-dot (U t) (Y t i)))
    (axis : ∀ t i,¬own i→realAbs (dot (W t i) (P t))≤b t*(K-dot (U t) (Y t i)))
    (rL : ∀ j,RealConverges (fun t=>Re t j) (e j)) (rz : ∀ t,dot (Re t) (P t)=0)
    (qL : ∀ j,RealConverges (fun t=>Rq t j) (q j)) (qz : ∀ t,dot (Rq t) (P t)=0)
    (eh : ∀ i : Fin n,Rot.run e (Fin.castAdd 3 i)=0) (ep : 0<dot e e)
    (qh : InCommonNormalPlane (Rot.run e) (Rot.run q)) (qp : 0<dot q q)
    (xh : InCommonNormalPlane (Rot.run e) (Rot.run x)) (xp : 0<dot x x) (qx : dot q x=0)
    (zh : ∀ i,InCommonNormalPlane (Rot.run e) (Rot.run (z i)))
    (zq : ∀ i,dot q (z i)=0) (zx : ∀ i,dot x (z i)≤0)
    (u0 : ∀ t,0≤u t) (ul : RealConverges u 0)
    (xL : ∀ j,RealConverges (fun t=>u t*H t j) (x j))
    (fL : ∀ i j,RealConverges (fun t=>F t i j) (z i j))
    (hc : ∀ t,dot (U t) (H t)≤K)
    (he : ∀ t,realAbs (dot (U t) (H t)-dot (P t) (H t))≤a t*(K-dot (U t) (H t)))
    (fc : ∀ t i,dot (U t) (F t i)≤K)
    (fe : ∀ t i,realAbs (dot (U t) (F t i)-dot (P t) (F t i))≤a t*(K-dot (U t) (F t i))) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      ((∃ C : Fin (k+1)→Fin (k+1)→R,(∀ i j,0≤C i j) ∧
        (∀ i j,i≠j→RealConverges (fun t=>dot (Fin.cases (U (σ t)) (F (σ t)) i)
          (Fin.cases (U (σ t)) (F (σ t)) j)) (C i j))) ∨
       ∃ c:R,0<c ∧
         let w := fun t=>compactSiteWeight (fun _ : Fin 1=>P (σ t)) 0
         RealConverges w 0 ∧ (∀ j,RealConverges (fun t=>w t*P (σ t) j) (-(c*x j))) ∧
         ∀ i,z i=(fun _=>0)) := by
  obtain ⟨σ,ss,m,v,m0,wl,vl,mass,plane⟩ := opposite_owner_macro_compact_plane U P Re W Y W0 Y0 g gL
    a b K own Rot e rot WL al b0 own0 gp gl bl YL cap err axis rL rz
  let w := fun t=>compactSiteWeight (fun _ : Fin 1=>P (σ t)) 0
  have w0 t : 0≤w t := AwgnFieldToolkit.le_of_lt (compact_weight_positive _ _)
  have Ls (X : Nat→R) (l : R) (h : RealConverges X l) := limit_along_strict_steps X l h σ ss
  have qv : dot q v=0 := by
    have L := limit_dot _ _ _ _ (fun j=>Ls _ _ (qL j)) vl
    have Z : (fun t=>dot (Rq (σ t)) (fun j=>w t*P (σ t) j))=(fun _=>0) := by
      funext t
      rw [dot_scale_right_real,qz,AwgnFieldToolkit.mul_zero]
    rw [Z] at L
    exact limit_unique _ _ _ L (limit_const 0)
  have vx : dot v x≤0 :=
    compact_polar_from_relative_scores (fun t=>U (σ t)) (fun t=>P (σ t)) (fun t=>H (σ t))
      w (fun t=>u (σ t)) (fun t=>a (σ t)) K m 0 v x
      wl (Ls _ _ ul) (by rw [AwgnFieldToolkit.mul_zero]) w0 (fun t=>u0 (σ t)) (Ls _ _ al)
      vl (fun j=>Ls _ _ (xL j)) (fun t=>hc (σ t)) (fun t=>he (σ t))
  have det : 0<dot q q*dot x x-dot q x*dot q x := by
    rw [qx]
    have M := AwgnFieldToolkit.mul_pos qp xp
    grind only
  refine ⟨σ,ss,?_⟩
  by_cases hm : 0<m
  · left
    let V := fun j=>v j/m
    have VL j : RealConverges (fun t=>P (σ t) j) (V j) := recovery_limit_when_weight_positive _ _ _ _ hm wl (vl j)
    have VR : V=(fun j=>(1/m)*v j) := by funext j;dsimp [V];grind only
    have VN : InCommonNormalPlane (Rot.run e) (Rot.run V) := by
      rw [VR,fixed_orthogonal_map_scale]
      exact scaled_normal_plane _ _ _ plane
    have Vq : dot q V=0 := by rw [VR,dot_scale_right_real,qv,AwgnFieldToolkit.mul_zero]
    have Vx : dot x V≤0 := by
      rw [VR,dot_scale_right_real,dot_comm x v]
      have H := AwgnFieldToolkit.mul_le_mul_of_nonneg_left vx
        (AwgnFieldToolkit.le_of_lt (inverse_positive_of_positive _ hm))
      rwa [AwgnFieldToolkit.mul_zero] at H
    let C : Fin (k+1)→Fin (n+3)→R := Fin.cases V z
    have Cn (i : Fin (k+1)) : InCommonNormalPlane (Rot.run e) (Rot.run (C i)) := Fin.cases VN zh i
    have Cq (i : Fin (k+1)) : dot q (C i)≤0 := by
      have E : dot q (C i)=0 := Fin.cases Vq zq i
      rw [E];exact AwgnFieldToolkit.le_refl
    have Cx (i : Fin (k+1)) : dot x (C i)≤0 := Fin.cases Vx zx i
    have H := common_plane_independent_polar_products (Rot.run e) (Rot.run q) (Rot.run x)
      (fun i=>Rot.run (C i)) eh (by rwa [Rot.dot_preserve]) qh xh (by rwa [Rot.dot_preserve])
      Cn (fun i=>by rw [Rot.dot_preserve];exact Cq i) (fun i=>by rw [Rot.dot_preserve];exact Cx i)
      (by rw [Rot.dot_preserve,qx];exact AwgnFieldToolkit.le_refl)
      (by simpa only [Rot.dot_preserve] using det)
    refine ⟨fun i j=>dot (C i) (C j),fun i j=>by simpa only [Rot.dot_preserve] using H i j,?_⟩
    have cross i : RealConverges (fun t=>dot (U (σ t)) (F (σ t) i)) (dot V (z i)) :=
      raw_score_limit_of_projected K _ (Ls _ _ al) (limit_const 0) (fun t=>a0 (σ t))
        (fun _=>AwgnFieldToolkit.le_refl) (fun t=>fc (σ t) i)
        (limit_dot _ _ _ _ VL (fun j=>Ls _ _ (fL i j)))
        (fun t=>by rw [AwgnFieldToolkit.add_zero];exact fe (σ t) i)
    intro i j
    refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
    · exact fun h=>False.elim (h rfl)
    · exact fun _=>cross j
    · intro _
      have E : (fun t=>dot (F (σ t) i) (U (σ t)))=(fun t=>dot (U (σ t)) (F (σ t) i)) := by funext t;rw [dot_comm]
      change RealConverges (fun t=>dot (F (σ t) i) (U (σ t))) (dot (z i) V)
      rw [E,dot_comm (z i)]
      exact cross i
    · exact fun _=>limit_dot _ _ _ _ (fun j=>Ls _ _ (fL i j)) (fun i=>Ls _ _ (fL j i))
  · right
    have M : m=0 := by grind only
    rw [M] at wl mass
    rw [AwgnFieldToolkit.zero_add] at mass
    have vP : 0<dot v v := centroid_heavy_self_positive _ mass
    have vZ i : dot v (z i)≤0 :=
      compact_polar_from_relative_scores (fun t=>U (σ t)) (fun t=>P (σ t)) (fun t=>F (σ t) i)
        w (fun _=>1) (fun t=>a (σ t)) K 0 1 v (z i)
        wl (limit_const 1) (by rw [AwgnFieldToolkit.zero_mul]) w0 (fun _=>by grind only) (Ls _ _ al) vl
        (fun j=>by simpa only [Lean.Grind.Semiring.one_mul] using Ls _ _ (fL i j))
        (fun t=>fc (σ t) i) (fun t=>fe (σ t) i)
    obtain ⟨c,cp,rel⟩ := common_normal_line_antipodal (Rot.run e) (Rot.run q)
      (Rot.run v) (Rot.run x) eh (by rwa [Rot.dot_preserve]) qh (by rwa [Rot.dot_preserve])
      plane xh (by rwa [Rot.dot_preserve]) (by rwa [Rot.dot_preserve])
      (by rwa [Rot.dot_preserve]) (by rwa [Rot.dot_preserve]) (by rwa [Rot.dot_preserve])
    have E : ∀ j,v j= -(c*x j) := by
      have D : Rot.run v=Rot.run (fun j=>(-c)*x j) := by
        rw [fixed_orthogonal_map_scale]
        funext j;have H:=rel j;grind only
      have J := orthogonal_map_injective Rot _ _ D
      intro j
      rw [J]
      grind only
    refine ⟨c,cp,wl,fun j=>by have H:=vl j;rwa [E] at H,fun i=>?_⟩
    have xx : dot x (z i)=0 := by
      have H := vZ i
      have V : v=(fun j=>(-c)*x j) := by funext j;rw [E];grind only
      rw [V,dot_scale_left_real] at H
      have P := zx i
      by_cases Z : dot x (z i)=0
      · exact Z
      · have P := AwgnFieldToolkit.mul_pos cp (show 0< -(dot x (z i)) by grind only);grind only
    let aux := fun j=> -((1:R)*q j+1*x j)
    have az : dot aux (z i)≤0 := by
      have Eq : aux=(fun j=>(-1:R)*q j+(-1:R)*x j) := by funext j;dsimp [aux];grind only
      rw [Eq,dot_comm (fun j=>_),AwgnFieldProjection.dot_add_right,dot_scale_right_real,dot_scale_right_real]
      rw [dot_comm (z i) q,dot_comm (z i) x,zq,xx]
      grind only
    exact strict_interior_polar_original_receiver_zero Rot e q x aux (z i) eh ep qh xh (zh i) det
      1 1 (by grind only) (by grind only) (fun _=>rfl)
      (by rw [zq];exact AwgnFieldToolkit.le_refl) (by rw [xx];exact AwgnFieldToolkit.le_refl) az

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
