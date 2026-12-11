import AWGNDualSimplexSquareSolve
import AWGNDualSimplexConvexify

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt div_mul_cancel)

set_option maxHeartbeats 2100000 in
/-- Cancel the pair's internal ray and the exterior opposition ray exactly;
leave all additional normal coordinates unrestricted. -/
theorem antipodal_pair_singleton_fixed_two_probe_balance {d : Nat}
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
    ∃ J : Nat,∃ Θ : Nat→Fin 2→R,∃ lam mu : Nat→R,
      (∀ t,0<lam t ∧ 0<mu t ∧ lam t+mu t=1) ∧
      RealConverges (fun t=>w (t+J)*(mu t/lam t)/z (t+J)) c ∧
      (∀ t,finSum (Θ t)=lam t) ∧
      (∀ t i,0<Θ t i ∧ lam t*α (t+J) i≤2*Θ t i ∧ Θ t i≤2*(lam t*α (t+J) i)) ∧
      let Y := fun t j=>coordinates (A (t+J)) (Θ t) j+mu t*B (t+J) j
      (∀ t,dot e (Y t)=0 ∧ dot y (Y t)=0) := by
  let E : Fin 2→Fin d→R := Fin.cases e (fun _ : Fin 1=>y)
  let T := fun v i=>dot (E i) v
  have scl r (V : Fin d→R) j : T (fun l=>r*V l) j=r*T V j := by
    dsimp [T];rw [dot_scale_right_real]
  have add (V U : Fin d→R) j : T (fun l=>V l+U l) j=T V j+T U j := by
    dsimp [T];rw [AwgnFieldProjection.dot_add_right]
  have commute (V : Fin 2→Fin d→R) (a : Fin 2→R) j :
      coordinates (fun i=>T (V i)) a j=T (coordinates V a) j := by
    unfold T
    rw [AwgnFieldProjection.dot_coordinates]
    rfl
  have mapL (X : Nat→Fin d→R) (l : Fin d→R) (H : ∀ j,RealConverges (fun t=>X t j) (l j)) j :
      RealConverges (fun t=>T (X t) j) (T l j) := limit_dot _ _ _ _ (fun _=>limit_const _) H
  let A' := fun t i=>T (A t i)
  let B' := fun t (_ : Fin 1)=>T (B t)
  let β : Nat→Fin 1→R := fun _ _=>1
  let refA : Fin 1→Fin 2→R := fun _=>T e
  let refB : Fin 0→Fin 2→R := fun i=>Fin.elim0 i
  have bmass t : finSum (β t)=1 := by
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
    change (1:R)+0=1
    grind only
  have bcoords t j : coordinates (B' t) (β t) j=T (B t) j := by
    unfold coordinates
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
    change (1:R)*T (B t) j+0=T (B t) j
    grind only
  have aLim (i : Fin 1) j : RealConverges (fun t=>u t i.succ*A' t i.succ j) (refA i j) := by
    have I : i=0 := Subsingleton.elim _ _
    subst i
    rw [show (0:Fin 1).succ=(1:Fin 2) from Fin.ext rfl]
    simpa only [A',refA,scl] using mapL _ _ aL j
  have bLim j : RealConverges (fun t=>z t*coordinates (B' t) (β t) j) (T y j) := by
    simpa only [bcoords,scl] using mapL _ _ yL j
  have xLim j : RealConverges (fun t=>w t*coordinates (A' t) (α t) j) (T x j) := by
    simpa only [A',commute,scl] using mapL _ _ xL j
  have anti j : T x j= -(c*T y j) := by
    have X : x=(fun j=>(-c)*y j) := by funext j;rw [ant];grind only
    rw [X,scl]
    grind only
  have ji : CoordinateIndependent (Fin.cases (T y) (joinVectors refA refB)) := by
    intro a H i
    have h0 := H 0
    have h1 := H 1
    change a 0*dot e y+(a 1*dot e e+0)=0 at h0
    change a 0*dot y y+(a 1*dot y e+0)=0 at h1
    have ye : dot y e=0 := (dot_comm _ _).trans ey
    rw [ey] at h0
    rw [ye] at h1
    have e0 := div_mul_cancel (a:=1) (show dot e e≠0 by grind only)
    have y0 := div_mul_cancel (a:=1) (show dot y y≠0 by grind only)
    have E0 := congrArg (fun z:R=>z*(1/dot e e)) h0
    have E1 := congrArg (fun z:R=>z*(1/dot y y)) h1
    have f0 : a 0=0 := by grind only
    have f1 : a 1=0 := by grind only
    refine Fin.cases f0 (fun i=>?_) i
    have I : i=0 := Subsingleton.elim _ _
    subst i
    exact f1
  obtain ⟨J,θ,γ,r,rp,rl,abox,bbox,al,bl,zero⟩ := dual_simplex_square_solve (p:=1) (q:=0)
    A' B' α u β (fun _ _=>0) w z ap (fun _ _=>by change (0:R)<1;grind only) am bmass wp zp
    refA refB (T x) (T y) c cp anti aLim (fun i=>Fin.elim0 i) xLim bLim rate
    (fun i=>by
      have E : (fun t=>(0:R)/(z t*β t i))=(fun _=>0) := by funext t;grind only
      rw [E];exact limit_const 0) ji
  obtain ⟨Θ,Γ,lam,mu,mass,ratio,sums,cmpA,_,zz⟩ := dual_simplex_convexify
    (fun t=>A' (t+J)) (fun t=>B' (t+J)) (fun t=>α (t+J)) θ (fun t=>β (t+J)) γ
    (fun t=>w (t+J)) (fun t=>z (t+J)) r c (fun t=>ap (t+J)) (fun _ _=>by change (0:R)<1;grind only)
    (fun t=>am (t+J)) (fun t=>bmass (t+J)) rp rl abox bbox al bl zero
  refine ⟨J,Θ,lam,mu,mass,ratio,fun t=>(sums t).1,fun t i=>?_,fun t=>?_⟩
  · have H:=cmpA t i
    exact ⟨H.1,H.2.1,by have J:=H.2.2;grind only⟩
  · let Y := fun j=>coordinates (A (t+J)) (Θ t) j+mu t*B (t+J) j
    have T0 j : T Y j=0 := by
      have H := zz t j
      have M := (sums t).2
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at M
      have W : coordinates (B' (t+J)) (Γ t) j=mu t*T (B (t+J)) j := by
        unfold coordinates
        rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size]
        change Γ t 0*T (B (t+J)) j+0=mu t*T (B (t+J)) j
        rw [M,AwgnFieldToolkit.add_zero]
      rw [W] at H
      dsimp only [A'] at H
      rw [commute] at H
      dsimp only [Y]
      rw [add,scl]
      exact H
    exact ⟨T0 0,T0 1⟩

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
