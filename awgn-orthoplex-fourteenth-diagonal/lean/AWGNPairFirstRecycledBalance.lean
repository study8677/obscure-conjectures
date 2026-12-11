import AWGNPairFirstRecycledCorrection
import AWGNDualSimplexSquareSolve
import AWGNDualSimplexConvexify

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt div_mul_cancel mul_pos)

set_option maxHeartbeats 2100000 in
/-- Cancel the pair's internal ray and the exterior opposition ray exactly;
leave all additional normal coordinates unrestricted. -/
theorem antipodal_pair_singleton_recycled_balance {d : Nat}
    (A : Nat→Fin 2→Fin d→R) (B : Nat→Fin d→R)
    (α u : Nat→Fin 2→R) (w z : Nat→R)
    (ap : ∀ t i,0<α t i) (am : ∀ t,finSum (α t)=1)
    (wp : ∀ t,0<w t) (zp : ∀ t,0<z t)
    (e y x : Fin d→R) (c : R)
    (ep : 0<dot e e) (yp : 0<dot y y) (ey : dot e y=0)
    (cp : 0<c) (ant : ∀ j,x j= -(c*y j))
    (aL : ∀ j,RealConverges (fun t=>u t 1*A t 1 j) (e j))
    (yL : ∀ j,RealConverges (fun t=>z t*B t j) (y j))
    (xL : ∀ j,RealConverges (fun t=>w t*coordinates (A t) (α t) j) (x j))
    (rate : ∀ i,RealConverges (fun t=>u t i/(w t*α t i)) 0) :
    ∃ J : Nat,∃ Θ : Nat→Fin 2→R,∃ lam mu g : Nat→R,
      (∀ t,0<lam t ∧ 0<mu t ∧ lam t+mu t=1) ∧ (∀ t,0<g t) ∧
      RealConverges (fun t=>w (t+J)*(mu t/lam t)/z (t+J)) c ∧
      RealConverges (fun t=>g t*lam t/w (t+J)) 1 ∧
      RealConverges (fun t=>g t*mu t/z (t+J)) c ∧
      (∀ t,finSum (Θ t)=lam t) ∧
      (∀ t i,0<Θ t i ∧ lam t*α (t+J) i≤2*Θ t i ∧ Θ t i≤2*(lam t*α (t+J) i)) ∧
      let Y := fun t j=>coordinates (A (t+J)) (Θ t) j+mu t*B (t+J) j
      (∀ t,dot e (Y t)=0 ∧ dot y (Y t)=0) ∧
      ∀ j,RealConverges (fun t=>g t*Y t j) 0 := by
  obtain ⟨J,δ,C,θ,b,dl,cl,cp',bp,eqB,θ0,θ1,box,ML,orth,small⟩ :=
    antipodal_pair_singleton_first_recycled_correction A B α u w z ap am wp zp e y x c ep yp ey cp ant aL yL xL rate
  let M := fun t=>finSum (θ t)
  let total := fun t=>M t+b t
  let lam := fun t=>M t/total t
  let mu := fun t=>b t/total t
  let Θ := fun t i=>θ t i/total t
  let g := fun t=>w (t+J)*total t
  have bEq t : w (t+J)*b t/z (t+J)=C t := by
    rw [eqB]
    have wn : w (t+J)≠0 := by have V:=wp (t+J);grind only
    have zn : z (t+J)≠0 := by have V:=zp (t+J);grind only
    have E := div_mul_cancel (a:=C t*z (t+J)) wn
    have E' := div_mul_cancel (a:=1) zn
    grind only
  have bL : RealConverges (fun t=>w (t+J)*b t/z (t+J)) c := by
    simpa only [bEq] using cl
  obtain ⟨pos,sum,comp,ratio⟩ := simplex_adjusted_convex_weights (fun t=>α (t+J))
    θ (fun t=>w (t+J)) (fun t=>z (t+J)) b c (fun t=>ap _) (fun t=>am _) bp bL box ML
  have Tp t : 0<total t := (pos t).1
  have Tn t : total t≠0 := by have H:=Tp t;grind only
  have gP t : 0<g t := mul_pos (wp _) (Tp t)
  have gA t : g t*lam t/w (t+J)=M t := by
    have wn : w (t+J)≠0 := by have H:=wp (t+J);grind only
    have B := div_mul_cancel (a:=1) wn
    have T := div_mul_cancel (a:=M t) (Tn t)
    dsimp only [g,lam]
    grind only
  have gB t : g t*mu t/z (t+J)=C t := by
    have T := div_mul_cancel (a:=b t) (Tn t)
    have H := bEq t
    dsimp only [g,mu]
    grind only
  let Old := fun t j=>coordinates (A (t+J)) (θ t) j+b t*B (t+J) j
  let Y := fun t j=>coordinates (A (t+J)) (Θ t) j+mu t*B (t+J) j
  have ye t : Y t=(fun j=>(1/total t)*Old t j) := by
    funext j
    have D : Θ t=(fun i=>(1/total t)*θ t i) := by funext i;dsimp only [Θ];grind only
    dsimp only [Y,Old,mu]
    rw [D,AwgnFieldProjection.coordinates_scale]
    grind only
  have gY t j : g t*Y t j=w (t+J)*Old t j := by
    rw [ye]
    have T := div_mul_cancel (a:=1) (Tn t)
    dsimp only [g]
    grind only
  refine ⟨J,Θ,lam,mu,g,(fun t=>(pos t).2),gP,ratio,(by simpa only [gA] using ML),
    (by simpa only [gB] using cl),sum,(fun t i=>?_),?_,?_⟩
  · have H := comp t i
    exact ⟨H.1,H.2.1,by have J:=H.2.2;grind only⟩
  · intro t
    change dot e (Y t)=0 ∧ dot y (Y t)=0
    rw [ye,dot_scale_right_real,dot_scale_right_real,(orth t).1,(orth t).2,AwgnFieldToolkit.mul_zero]
    exact ⟨rfl,rfl⟩
  · intro j
    change RealConverges (fun t=>g t*Y t j) 0
    simpa only [gY] using small j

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
