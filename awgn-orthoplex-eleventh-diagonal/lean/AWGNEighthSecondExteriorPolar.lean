import AWGNEighthPairTwoPolarCompactDispatch
import AWGNEighthTriangleSingletonPlanePolar
import AWGNEighthTriangleSingletonPlaneDispatch
import AWGNPhysicalOppositePairCompactFour
import AWGNPhysicalOppositePairCompact
import AWGNFourInteriorPhysicalUtilities
import AWGNCommonPlaneTwoPolarBoundary
import AWGNResidualAntipodalDirection

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm basisVec CoordinateIndependent)
open AwgnBisection (StrictSteps)

set_option maxHeartbeats 1700000 in
/-- After a second physical balance, the exterior heavy polar selects
the remaining line. Either all k+1 finite scores are nonnegative, or
the second macro points opposite that exterior polar and every finite
receiver limit is exactly zero. -/
theorem second_macro_exterior_polar_compact_four {n k : Nat}
    (U P Re Rq H : Nat→Fin (n+4)→R) (F : Nat→Fin k→Fin (n+4)→R)
    (W Y : Nat→Fin n→Fin (n+4)→R)
    (W0 Y0 : Fin n→Fin (n+4)→R) (g : Nat→Fin n→R) (gL : Fin n→R)
    (a b u : Nat→R) (K : R) (own : Fin n→Prop)
    (Rot : FixedOrthogonalMap (n+4)) (e q x : Fin (n+4)→R) (z : Fin k→Fin (n+4)→R)
    (rot : ∀ i,Rot.run (W0 i)=basisVec (Fin.castAdd 4 i))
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
    (wi : CoordinateIndependent W0)
    (eh : ∀ i,dot (W0 i) e=0) (ep : 0<dot e e)
    (qh : ∀ i,dot (W0 i) q=0) (qp : 0<dot q q)
    (eq : dot e q=0)
    (xh : ∀ i,dot (W0 i) x=0) (xp : 0<dot x x) (qx : dot q x=0) (ex : dot e x=0)
    (zh : ∀ i j,dot (W0 j) (z i)=0)
    (ze : ∀ i,dot e (z i)=0) (zq : ∀ i,dot q (z i)=0) (zx : ∀ i,dot x (z i)≤0)
    (u0 : ∀ t,0≤u t) (ul : RealConverges u 0)
    (xL : ∀ j,RealConverges (fun t=>u t*H t j) (x j))
    (fL : ∀ i j,RealConverges (fun t=>F t i j) (z i j))
    (hc : ∀ t,dot (U t) (H t)≤K)
    (he : ∀ t,realAbs (dot (U t) (H t)-dot (P t) (H t))≤a t*(K-dot (U t) (H t)))
    (fc : ∀ t i,dot (U t) (F t i)≤K)
    (fe : ∀ t i,realAbs (dot (U t) (F t i)-dot (P t) (F t i))≤a t*(K-dot (U t) (F t i))) :
    ∃ σ : Nat→Nat,StrictSteps σ ∧
      (TargetMacroLimitEdges k (fun t=>U (σ t)) (fun t=>F (σ t)) ∨
       ∃ c:R,0<c ∧
         let w := fun t=>compactSiteWeight (fun _ : Fin 1=>P (σ t)) 0
         RealConverges w 0 ∧ (∀ j,RealConverges (fun t=>w t*P (σ t) j) (-(c*x j))) ∧
         ∀ i,dot x (z i)=0) := by
  obtain ⟨σ,ss,m,v,m0,wl,vl,mass,plane⟩ := opposite_owner_macro_compact_plane_four U P Re W Y W0 Y0 g gL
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
  have en : dot e v=0 := by have H:=plane.2;rwa [Rot.dot_preserve] at H
  have vn i : dot (W0 i) v=0 := by rw [←Rot.dot_preserve,rot,dot_comm,basis_dot,plane.1]
  let A2 : Fin 2→Fin (n+4)→R := Fin.cases e (fun _ : Fin 1=>q)
  have ai : CoordinateIndependent A2 := gram_det_independent_pair e q
    (by rw [eq];have H:=AwgnFieldToolkit.mul_pos ep qp;grind only)
  let E : Fin (n+2)→Fin (n+4)→R := AwgnFieldProjection.joinVectors W0 A2
  have Ei : CoordinateIndependent E := AwgnFieldProjection.independent_orthogonal_join W0 A2 wi ai
    (fun i j=>Fin.cases (eh i) (fun _=>qh i) j)
  have N (v : Fin (n+4)→R) (NW : ∀ j,dot (W0 j) v=0) (Ne : dot e v=0) (Nq : dot q v=0) j :
      dot (E j) v=0 := by
    refine Fin.addCases (fun j=>?_) (fun j=>?_) j
    · simpa only [E,AwgnFieldProjection.joinVectors,Fin.addCases_left] using NW j
    · rw [show E (Fin.natAdd n j)=A2 j by simp only [E,AwgnFieldProjection.joinVectors,Fin.addCases_right]]
      exact Fin.cases Ne (fun _=>Nq) j
  have UV : RelativeScoreTail (fun t=>dot (U (σ t)) (H (σ t))) (fun t=>dot (P (σ t)) (H (σ t))) K :=
    ⟨fun t=>hc (σ t),fun t=>a (σ t),fun _=>0,fun t=>a0 (σ t),fun _=>AwgnFieldToolkit.le_refl,
      Ls _ _ al,limit_const 0,fun t=>by rw [AwgnFieldToolkit.add_zero];exact he (σ t)⟩
  have UF i : RelativeScoreTail (fun t=>dot (U (σ t)) (F (σ t) i)) (fun t=>dot (P (σ t)) (F (σ t) i)) K :=
    ⟨fun t=>fc (σ t) i,fun t=>a (σ t),fun _=>0,fun t=>a0 (σ t),fun _=>AwgnFieldToolkit.le_refl,
      Ls _ _ al,limit_const 0,fun t=>by rw [AwgnFieldToolkit.add_zero];exact fe (σ t) i⟩
  have out := triangle_singleton_two_plane_polar_dispatch E Ei (fun t=>U (σ t)) (fun t=>P (σ t))
    (fun t=>H (σ t)) (fun t=>F (σ t)) w (fun t=>u (σ t)) m K v x z
    m0 w0 (fun t=>u0 (σ t)) wl (Ls _ _ ul) vl (fun j=>Ls _ _ (xL j))
    (fun i j=>Ls _ _ (fL i j)) (N _ vn en qv) (N _ xh ex qx)
    (fun i=>N _ (zh i) (ze i) (zq i)) mass xp UV UF zx
  refine ⟨σ,ss,?_⟩
  rcases out with lim|⟨Ed,Ct,D,Ne,sc,ls,sm⟩|⟨mz,⟨c,cp,rel⟩,vx⟩
  · exact Or.inl lim
  · exact Or.inl (finite_selector_lift_target _ _ Ed Ct D Ne sc ls sm)
  · exact Or.inr ⟨c,cp,by rwa [mz] at wl,fun j=>by simpa only [rel] using vl j,vx⟩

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
