import AWGNPairSingletonFixedTwoProbes
import AWGNDualSimplexSquareSolve
import AWGNDualSimplexConvexify

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (le_of_lt div_mul_cancel mul_pos)

set_option maxHeartbeats 2100000 in
/-- Cancel the pair's internal ray and the exterior opposition ray exactly;
leave all additional normal coordinates unrestricted. -/
theorem antipodal_pair_singleton_first_recycled_correction {d : Nat}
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
    ∃ J : Nat,∃ δ C : Nat→R,∃ Θ : Nat→Fin 2→R,∃ b : Nat→R,
      RealConverges δ 0 ∧ RealConverges C c ∧
      (∀ t,0<C t) ∧ (∀ t,0<b t) ∧
      (∀ t,b t=C t*z (t+J)/w (t+J)) ∧
      (∀ t,Θ t 0=α (t+J) 0) ∧
      (∀ t,Θ t 1=α (t+J) 1+δ t*u (t+J) 1/w (t+J)) ∧
      (∀ t i,3*α (t+J) i/4≤Θ t i ∧ Θ t i≤5*α (t+J) i/4) ∧
      RealConverges (fun t=>finSum (Θ t)) 1 ∧
      let Y := fun t j=>coordinates (A (t+J)) (Θ t) j+b t*B (t+J) j
      (∀ t,dot e (Y t)=0 ∧ dot y (Y t)=0) ∧
      ∀ j,RealConverges (fun t=>w (t+J)*Y t j) 0 := by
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
  let N : Nat→Fin 2→Fin 2→R := fun t=>Fin.cases
    (fun j=>z t*T (B t) j) (fun i j=>u t i.succ*A' t i.succ j)
  let N0 : Fin 2→Fin 2→R := Fin.cases (T y) (joinVectors refA refB)
  let X := fun t j=> -(w t*coordinates (A' t) (α t) j)
  let k0 : Fin 2→R := Fin.cases c (fun _=>0)
  have NL i j : RealConverges (fun t=>N t i j) (N0 i j) := by
    refine Fin.cases ?_ ?_ i
    · simpa only [N,N0,Fin.cases_zero,bcoords] using bLim j
    · intro a
      obtain rfl : a=0 := Subsingleton.elim _ _
      have z : joinVectors refA refB (0:Fin 1)=refA 0 := Fin.addCases_left (m:=1) (n:=0) (i:=0)
      simpa only [N,N0,Fin.cases_succ,z] using aLim 0 j
  have rep : coordinates N0 k0=(fun j=> -(T x j)) := by
    funext j
    rw [coordinates,AwgnFieldProjection.finSum_succ]
    simp only [N0,k0,Fin.cases_zero,Fin.cases_succ,AwgnFieldToolkit.zero_mul,
      AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero,anti]
    grind only
  obtain ⟨J,C,CL,CE⟩ := moving_square_basis_exact_tail N N0 X _ k0 ji NL
    (fun j=>limit_neg _ _ (xLim j)) rep
  let a0 := fun t=>α (t+J)
  let u0 := fun t=>u (t+J)
  let w0 := fun t=>w (t+J)
  let δ := fun t (i : Fin 1)=>C t i.succ
  have lδ i : RealConverges (fun t=>δ t i) 0 := CL _
  have lC : RealConverges (fun t=>C t 0) c := CL 0
  obtain ⟨N1,HN1⟩ := limit_strict_positive_eventually lC cp
  obtain ⟨N2,HN2⟩ := simplex_perturbation_eventually_close a0 u0 δ w0 (fun t=>ap _) (fun t=>wp _) lδ
    (fun i=>convergence_after_common_tail _ _ (rate i) J)
  let J0 := N1+N2
  let τ := fun t=>t+J0
  let it := fun t=>τ t+J
  have E t : it t=t+(J0+J) := Nat.add_assoc ..
  let ρ := simplexPerturbWeights a0 u0 δ w0
  let θ := fun t=>ρ (τ t)
  let b := fun t=>C (τ t) 0*z (it t)/w (it t)
  have Cp t : 0<C (τ t) 0 := HN1 _ (by dsimp [τ,J0];omega)
  have bp t : 0<b t := (dual_positive_quantities_nonzero _ _
    (mul_pos (Cp t) (zp _)) (wp _)).2.2.2
  have box t i : 3*α (it t) i/4≤θ t i ∧ θ t i≤5*α (it t) i/4 :=
    HN2 (τ t) (by dsimp [τ,J0];omega) i
  have M := simplex_perturbation_mass_limit a0 u0 δ w0 (fun t=>am _) (fun t=>ap _) (fun t=>wp _) lδ
    (fun i=>convergence_after_common_tail _ _ (rate i) J)
  have ML : RealConverges (fun t=>finSum (θ t)) 1 := convergence_after_common_tail _ _ M J0
  let Y := fun t j=>coordinates (A (it t)) (θ t) j+b t*B (it t) j
  have sc t j : w (it t)*Y t j=w (it t)*coordinates (A (it t)) (α (it t)) j+
        δ (τ t) 0*(u (it t) 1*A (it t) 1 j)+C (τ t) 0*(z (it t)*B (it t) j) := by
    have wn : w (it t)≠0 := by have P:=wp (it t);grind only
    have Z := simplex_perturbation_coordinates (A (it t)) a0 u0 δ w0 (τ t) j
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at Z
    have one : (0:Fin 1).succ=(1:Fin 2) := Fin.ext rfl
    rw [one] at Z
    change coordinates (A (it t)) (θ t) j=coordinates (A (it t)) (α (it t)) j+
      δ (τ t) 0*u (it t) 1/w (it t)*A (it t) 1 j at Z
    have V := div_mul_cancel (a:=δ (τ t) 0*u (it t) 1) wn
    have B := div_mul_cancel (a:=C (τ t) 0*z (it t)) wn
    dsimp only [Y,b]
    rw [Z]
    grind only
  have scL j : RealConverges (fun t=>w (it t)*Y t j) 0 := by
    have lift (X : Nat→R) (a : R) (H : RealConverges X a) : RealConverges (fun t=>X (it t)) a := by
      simpa only [it,τ] using convergence_after_common_tail _ _ (convergence_after_common_tail X a H J) J0
    have lp := lift _ _ (xL j)
    have le := limit_mul _ _ _ _ (convergence_after_common_tail _ _ (lδ 0) J0) (lift _ _ (aL j))
    have ly := limit_mul _ _ _ _ (convergence_after_common_tail _ _ lC J0) (lift _ _ (yL j))
    have out := limit_add _ _ _ _ (limit_add _ _ _ _ lp le) ly
    rw [AwgnFieldToolkit.zero_mul,AwgnFieldToolkit.add_zero, ant j] at out
    rw [show -(c*y j)+c*y j=0 by grind only] at out
    simpa only [sc] using out
  have probes t j : T (Y t) j=0 := by
    have Z := congrFun (CE (τ t)) j
    rw [coordinates,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
      AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero] at Z
    simp only [N,X,Fin.cases_zero,Fin.cases_succ,commute,A'] at Z
    have one : (0:Fin 1).succ=(1:Fin 2) := Fin.ext rfl
    rw [one] at Z
    have h := congrArg (fun p=>T p j) (funext (sc t) : (fun k=>w (it t)*Y t k)=_)
    simp only [scl,add] at h
    have D : δ (τ t) 0=C (τ t) 1 := by dsimp [δ] <;> rw [one]
    rw [D] at h
    have gt' := wp (it t)
    have nz : w (it t)≠0 := by grind only
    have inv := div_mul_cancel (a:=1) nz
    have S := congrArg (fun z:R=>z*(1/w (it t))) h
    grind only
  refine ⟨J0+J,(fun t=>δ (τ t) 0),(fun t=>C (τ t) 0),θ,b,
    convergence_after_common_tail _ _ (lδ 0) J0,convergence_after_common_tail _ _ lC J0,
    Cp,bp,?_,?_,?_,?_,ML,?_,?_⟩
  · intro t;rw [←E] <;> rfl
  · intro t;rw [←E] <;> rfl
  · intro t;rw [←E]
    have h : (0:Fin 1).succ=(1:Fin 2) := Fin.ext rfl
    have T : θ t (0:Fin 1).succ=α (it t) (0:Fin 1).succ+
        δ (τ t) 0*u (it t) (0:Fin 1).succ/w (it t) := rfl
    rwa [h] at T
  · intro t i;rw [←E];exact box t i
  · intro t
    have h : dot e (Y t)=0 ∧ dot y (Y t)=0 := ⟨probes t 0,probes t 1⟩
    simpa only [Y,E] using h
  · intro j;simpa only [←E] using scL j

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
