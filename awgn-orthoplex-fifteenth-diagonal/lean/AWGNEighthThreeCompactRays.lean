import AWGNEighthTwoMacroExteriorSingletonDispatch
import AWGNPlanarOppositeClassification
import AWGNRotatedDualSimplexSingletonSolve

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum joinVectors CoordinateIndependent)
open AwgnFieldToolkit (mul_pos le_of_lt div_mul_cancel)
open PlanarAux (Point score perp OppositePlanarRays)

def planarNormalPoint {n : Nat} (J : FixedOrthogonalMap (n+2)) (x : Fin (n+2)→R) : Point :=
  ⟨J.run x (Fin.natAdd n (0:Fin 2)),J.run x (Fin.natAdd n (1:Fin 2))⟩

theorem fixed_map_add_for_compact_rays {d : Nat} (J : FixedOrthogonalMap d) (x y : Fin d→R) :
    J.run (fun j=>x j+y j)=(fun j=>J.run x j+J.run y j) := by
  have E : (fun j=>x j+y j)=vectorMix x y 1 1 := by funext j;unfold vectorMix;grind only
  rw [E,J.mix_preserve]
  funext j;unfold vectorMix;grind only

set_option maxHeartbeats 2600000 in
theorem three_nonacute_compact_rays_in_normal_plane {n : Nat}
    (W : Fin n→Fin (n+2)→R) (Wi : CoordinateIndependent W)
    (p q e : Fin (n+2)→R)
    (pn : ∀ i,dot (W i) p=0) (qn : ∀ i,dot (W i) q=0) (en : ∀ i,dot (W i) e=0)
    (pp : 0<dot p p) (qp : 0<dot q q) (ep : 0<dot e e)
    (pq : dot p q≤0) (pe : dot p e≤0) (qe : dot q e≤0) :
    (∃ a b:R,0<a ∧ 0<b ∧ ∀ j,a*p j+b*q j=0) ∨
    (∃ a b:R,0<a ∧ 0<b ∧ ∀ j,a*p j+b*e j=0) ∨
    (∃ a b:R,0<a ∧ 0<b ∧ ∀ j,a*q j+b*e j=0) ∨
    (∃ c d:R,0<c ∧ 0<d ∧ (∀ j,p j= -(c*q j+d*e j)) ∧
       CoordinateIndependent (Fin.cases q (fun _ : Fin 1=>e)) ∧
       ∀ f : Fin (n+2)→R,(∀ i,dot (W i) f=0)→dot p f≤0→dot q f≤0→dot e f≤0→f=(fun _=>0)) := by
  obtain ⟨J,head,_⟩ := canonical_head_polar_transport W Wi
  let P := planarNormalPoint J p
  let Q := planarNormalPoint J q
  let E := planarNormalPoint J e
  have dotP x y (xn : ∀ i,dot (W i) x=0) :
      score (planarNormalPoint J x) (planarNormalPoint J y)=dot x y := by
    have H := J.dot_preserve x y
    unfold dot at H
    rw [AwgnFieldProjection.finSum_partition (m:=n) (k:=2)] at H
    have h : (fun i : Fin n=>J.run x (Fin.castAdd 2 i)*J.run y (Fin.castAdd 2 i))=(fun _=>0) := by
      funext i
      rw [head x xn,AwgnFieldToolkit.zero_mul]
    rw [h,AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.zero_add] at H
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at H
    exact H
  have coordinate_zero (x : Fin (n+2)→R) (hd : ∀ i,J.run x (Fin.castAdd 2 i)=0)
      (x0 : (planarNormalPoint J x).x=0) (x1 : (planarNormalPoint J x).y=0) : x=(fun _=>0) := by
    apply orthogonal_map_injective J
    rw [fixed_orthogonal_map_zero]
    funext j
    refine Fin.addCases (m:=n) (n:=2) hd (fun i=>?_) j
    refine Fin.cases x0 (fun i=>?_) i
    have K : i=0 := Subsingleton.elim _ _
    subst i
    exact x1
  have addpair (x y : Fin (n+2)→R) (a b : R) :
      J.run (fun j=>a*x j+b*y j)=(fun j=>a*J.run x j+b*J.run y j) := by
    rw [fixed_map_add_for_compact_rays,fixed_orthogonal_map_scale,fixed_orthogonal_map_scale]
  have opposite (x y : Fin (n+2)→R) (xn : ∀ i,dot (W i) x=0) (yn : ∀ i,dot (W i) y=0)
      (H : OppositePlanarRays (planarNormalPoint J x) (planarNormalPoint J y)) :
      ∃ a b : R,0<a ∧ 0<b ∧ ∀ j,a*x j+b*y j=0 := by
    obtain ⟨a,b,ap,bp,h0,h1⟩ := H
    let F := fun j=>a*x j+b*y j
    have e := addpair x y a b
    have hd i : J.run F (Fin.castAdd 2 i)=0 := by
      change J.run (fun j=>a*x j+b*y j) (Fin.castAdd 2 i)=0
      rw [e]
      simp only [head x xn,head y yn]
      grind only
    have z0 : (planarNormalPoint J F).x=0 := by
      unfold planarNormalPoint F at *
      rw [e]
      exact h0
    have z1 : (planarNormalPoint J F).y=0 := by
      unfold planarNormalPoint F at *
      rw [e]
      exact h1
    exact ⟨a,b,ap,bp,fun j=>congrFun (coordinate_zero F hd z0 z1) j⟩
  have PP : 0<score P P := by simpa only [P,dotP _ _ pn] using pp
  have QQ : 0<score Q Q := by simpa only [Q,dotP _ _ qn] using qp
  have EE : 0<score E E := by simpa only [E,dotP _ _ en] using ep
  have PQ : score P Q≤0 := by simpa only [P,Q,dotP _ _ pn] using pq
  have PE : score P E≤0 := by simpa only [P,E,dotP _ _ pn] using pe
  have QE : score Q E≤0 := by simpa only [Q,E,dotP _ _ qn] using qe
  rcases PlanarAux.three_nonacute_nonzero_positive_span_or_opposite P Q E PP QQ EE PQ PE QE with
    H|H|H|⟨det,a,b,c,ap,bp,cp,h0,h1⟩
  · exact Or.inl (opposite p q pn qn H)
  · exact Or.inr (Or.inl (opposite p e pn en H))
  · exact Or.inr (Or.inr (Or.inl (opposite q e qn en H)))
  · right;right;right
    let C := fun j=>a*p j+b*q j+c*e j
    have hs : J.run C=(fun j=>a*J.run p j+b*J.run q j+c*J.run e j) := by
      unfold C
      rw [fixed_map_add_for_compact_rays,addpair,fixed_orthogonal_map_scale]
    have Ch i : J.run C (Fin.castAdd 2 i)=0 := by
      rw [hs]
      simp only [head p pn,head q qn,head e en]
      grind only
    have C0 : (planarNormalPoint J C).x=0 := by
      unfold planarNormalPoint
      rw [hs]
      exact h0
    have C1 : (planarNormalPoint J C).y=0 := by
      unfold planarNormalPoint
      rw [hs]
      exact h1
    have Cz := coordinate_zero C Ch C0 C1
    have AN : a≠0 := by grind only
    refine ⟨b/a,c/a,(dual_positive_quantities_nonzero _ _ bp ap).2.2.2,
      (dual_positive_quantities_nonzero _ _ cp ap).2.2.2,fun j=>?_,?_,?_⟩
    · have H := congrFun Cz j
      have A := div_mul_cancel (a:=1) AN
      have B := div_mul_cancel (a:=b) AN
      have D := div_mul_cancel (a:=c) AN
      have S := congrArg (fun x:R=>x*(1/a)) H
      dsimp [C] at *
      grind only
    · have dqe : perp Q E≠0 := by
        intro H
        have X := congrArg (fun x:R=>x*Q.y) h0
        have Y := congrArg (fun x:R=>x*Q.x) h1
        have D : a*perp P Q=0 := by unfold perp at *;grind only
        have A := div_mul_cancel (a:=1) AN
        have R := congrArg (fun x:R=>x*(1/a)) D
        exact det (by grind only)
      intro u uz i
      let L := fun j=>u 0*q j+u 1*e j
      have hz : L=(fun _=>0) := by
        funext j
        have H := uz j
        unfold coordinates at H
        rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
          AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at H
        exact H
      have hx : u 0*Q.x+u 1*E.x=0 := by
        have H := addpair q e (u 0) (u 1)
        change J.run L=_ at H
        rw [hz,fixed_orthogonal_map_zero] at H
        exact (congrFun H (Fin.natAdd n (0:Fin 2))).symm
      have hy : u 0*Q.y+u 1*E.y=0 := by
        have H := addpair q e (u 0) (u 1)
        change J.run L=_ at H
        rw [hz,fixed_orthogonal_map_zero] at H
        exact (congrFun H (Fin.natAdd n (1:Fin 2))).symm
      have u0 : u 0=0 := by
        have A := congrArg (fun x:R=>x*E.y) hx
        have B := congrArg (fun x:R=>x*E.x) hy
        have H : u 0*perp Q E=0 := by unfold perp;grind only
        have I := div_mul_cancel (a:=1) dqe
        have R := congrArg (fun x:R=>x*(1/perp Q E)) H
        grind only
      have u1 : u 1=0 := by
        have A := congrArg (fun x:R=>x*Q.y) hx
        have B := congrArg (fun x:R=>x*Q.x) hy
        have H : u 1*perp Q E=0 := by unfold perp;grind only
        have I := div_mul_cancel (a:=1) dqe
        have R := congrArg (fun x:R=>x*(1/perp Q E)) H
        grind only
      refine Fin.cases u0 (fun j=>?_) i
      have K : j=0 := Subsingleton.elim _ _
      subst j
      exact u1
    · intro f fn pf qf ef
      obtain ⟨f0,f1⟩ := PlanarAux.planar_positive_span_polar_zero P Q E (planarNormalPoint J f)
        a b c ap bp cp det h0 h1
        (by simpa only [P,dotP _ _ pn] using pf) (by simpa only [Q,dotP _ _ qn] using qf)
        (by simpa only [E,dotP _ _ en] using ef)
      exact coordinate_zero f (head f fn) f0 f1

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
