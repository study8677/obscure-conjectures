import AWGNDualSimplexSquareSolve
import AWGNMovingFrameNormalization
import AWGNDualSimplexDensityAdjust
import AWGNTriangleSingletonNormalSolve
import AWGNStableSecondBalance

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (mul_pos le_of_lt div_mul_cancel)

set_option maxHeartbeats 2500000 in
theorem dual_simplex_singleton_square_solve {p q : Nat}
    (A : Nat→Fin (p+1)→Fin ((p+q)+2)→R) (B : Nat→Fin (q+1)→Fin ((p+q)+2)→R)
    (α uA : Nat→Fin (p+1)→R) (β uB : Nat→Fin (q+1)→R) (w u : Nat→R)
    (ap : ∀ t i,0<α t i) (bp : ∀ t i,0<β t i) (am : ∀ t,finSum (α t)=1) (bm : ∀ t,finSum (β t)=1)
    (wp : ∀ t,0<w t) (up : ∀ t,0<u t)
    (eA : Fin p→Fin ((p+q)+2)→R) (eB : Fin q→Fin ((p+q)+2)→R)
    (Y : Nat→Fin ((p+q)+2)→R) (v : Nat→R) (vp : ∀ t,0<v t)
    (x y z : Fin ((p+q)+2)→R) (c d : R) (cp : 0<c) (dp : 0<d)
    (ant : ∀ j,x j= -(c*y j+d*z j))
    (zL : ∀ j,RealConverges (fun t=>v t*Y t j) (z j))
    (aL : ∀ i : Fin p,∀ j,RealConverges (fun t=>uA t i.succ*A t i.succ j) (eA i j))
    (bL : ∀ i : Fin q,∀ j,RealConverges (fun t=>uB t i.succ*B t i.succ j) (eB i j))
    (xL : ∀ j,RealConverges (fun t=>w t*coordinates (A t) (α t) j) (x j))
    (yL : ∀ j,RealConverges (fun t=>u t*coordinates (B t) (β t) j) (y j))
    (aRate : ∀ i,RealConverges (fun t=>uA t i/(w t*α t i)) 0)
    (bRate : ∀ i,RealConverges (fun t=>uB t i/(u t*β t i)) 0)
    (ind : CoordinateIndependent (Fin.cases y (Fin.cases z (joinVectors eA eB)))) :
    ∃ J : Nat,∃ θ : Nat→Fin (p+1)→R,∃ γ : Nat→Fin (q+1)→R,∃ r s : Nat→R,
      (∀ t,0<r t) ∧ (∀ t,0<s t) ∧ RealConverges (fun t=>w (t+J)*r t/u (t+J)) c ∧
      RealConverges (fun t=>w (t+J)*s t/v (t+J)) d ∧
      (∀ t i,3*α (t+J) i/4≤θ t i ∧ θ t i≤5*α (t+J) i/4) ∧
      (∀ t i,3*β (t+J) i/4≤γ t i ∧ γ t i≤5*β (t+J) i/4) ∧
      RealConverges (fun t=>finSum (θ t)) 1 ∧ RealConverges (fun t=>finSum (γ t)) 1 ∧
      ∀ t j,coordinates (A (t+J)) (θ t) j+r t*coordinates (B (t+J)) (γ t) j+s t*Y (t+J) j=0 := by
  let U := fun t (i : Fin p) j=>uA t i.succ*A t i.succ j
  let V := fun t (i : Fin q) j=>uB t i.succ*B t i.succ j
  let N : Nat→Fin ((p+q)+2)→Fin ((p+q)+2)→R := fun t=>Fin.cases
    (fun j=>u t*coordinates (B t) (β t) j) (Fin.cases (fun j=>v t*Y t j) (joinVectors (U t) (V t)))
  let N0 : Fin ((p+q)+2)→Fin ((p+q)+2)→R := Fin.cases y (Fin.cases z (joinVectors eA eB))
  let target := fun t j=> -(w t*coordinates (A t) (α t) j)
  let coeff : Fin ((p+q)+2)→R := Fin.cases c (Fin.cases d (fun _=>0))
  have NL i j : RealConverges (fun t=>N t i j) (N0 i j) := by
    refine Fin.cases (yL j) (fun i=>?_) i
    refine Fin.cases (zL j) (fun i=>?_) i
    refine Fin.addCases (fun i=>?_) (fun i=>?_) i
    · simpa only [N,N0,U,Fin.cases_succ,AwgnFieldProjection.joinVectors,Fin.addCases_left] using aL i j
    · simpa only [N,N0,V,Fin.cases_succ,AwgnFieldProjection.joinVectors,Fin.addCases_right] using bL i j
  have rep : coordinates N0 coeff=(fun j=> -(x j)) := by
    funext j
    unfold coordinates
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ]
    simp only [N0,coeff,Fin.cases_zero,Fin.cases_succ,AwgnFieldToolkit.zero_mul,
      AwgnFieldProjection.finSum_zero,AwgnFieldToolkit.add_zero,ant]
    grind only
  obtain ⟨J,c0,cL,cz⟩ := moving_square_basis_exact_tail N N0 target _ coeff ind NL (fun j=>limit_neg _ _ (xL j)) rep
  let C := fun t=>c0 t 0
  let G := fun t=>c0 t (0:Fin ((p+q)+1)).succ
  let D := fun t (i : Fin p)=>c0 t (Fin.castAdd q i).succ.succ
  let E := fun t (i : Fin q)=>c0 t (Fin.natAdd p i).succ.succ
  have CL : RealConverges C c := cL 0
  have GL : RealConverges G d := cL (0:Fin ((p+q)+1)).succ
  have DL i : RealConverges (fun t=>D t i) 0 := cL _
  have EL i : RealConverges (fun t=>E t i) 0 := cL _
  let e := fun t i=>E t i/C t
  have el i : RealConverges (fun t=>e t i) 0 := by
    have L := limit_mul _ _ _ _ (EL i) (convergent_inverse_of_positive_limit C c cp CL)
    rw [AwgnFieldToolkit.zero_mul] at L
    have J : (fun t=>E t i*(1/C t))=(fun t=>e t i) := by funext t;dsimp [e];grind only
    rwa [J] at L
  let a0 := fun t=>α (t+J)
  let b0 := fun t=>β (t+J)
  let dA := fun t=>uA (t+J)
  let dB := fun t=>uB (t+J)
  let W := fun t=>w (t+J)
  let Uu := fun t=>u (t+J)
  have lift (x : Nat→R) (l : R) (H : RealConverges x l) := convergence_after_common_tail x l H J
  obtain ⟨J0,Cp⟩ := limit_strict_positive_eventually CL cp
  obtain ⟨J1,AB⟩ := simplex_perturbation_eventually_close a0 dA D W (fun t=>ap _) (fun t=>wp _)
    DL (fun i=>lift _ _ (aRate i))
  obtain ⟨J2,BB⟩ := simplex_perturbation_eventually_close b0 dB e Uu (fun t=>bp _) (fun t=>up _)
    el (fun i=>lift _ _ (bRate i))
  obtain ⟨J3,Gp⟩ := limit_strict_positive_eventually GL dp
  let T := J0+J1+J2+J3
  let σ := fun t=>t+T
  have eq t : σ t+J=t+(T+J) := Nat.add_assoc ..
  let θ := simplexPerturbWeights a0 dA D W
  let γ := simplexPerturbWeights b0 dB e Uu
  have Mθ := simplex_perturbation_mass_limit a0 dA D W (fun t=>am _) (fun t=>ap _) (fun t=>wp _)
    DL (fun i=>lift _ _ (aRate i))
  have Mγ := simplex_perturbation_mass_limit b0 dB e Uu (fun t=>bm _) (fun t=>bp _) (fun t=>up _)
    el (fun i=>lift _ _ (bRate i))
  let r := fun t=>C (σ t)*Uu (σ t)/W (σ t)
  let f := fun t=>G (σ t)*v (σ t+J)/W (σ t)
  have Wn t : W t≠0 := by have H:=wp (t+J);change 0<W t at H;grind only
  have Un t : Uu t≠0 := by have H:=up (t+J);change 0<Uu t at H;grind only
  have Cps t : 0<C (σ t) := Cp _ (by dsimp [σ,T];omega)
  have Cn t : C (σ t)≠0 := by have H:=Cps t;grind only
  have rW t : r t*W (σ t)=C (σ t)*Uu (σ t) := div_mul_cancel (Wn _)
  have rp t : 0<r t := (dual_positive_quantities_nonzero _ _ (mul_pos (Cps t) (up _)) (wp _)).2.2.2
  have ratio : RealConverges (fun t=>w (t+(T+J))*r t/u (t+(T+J))) c := by
    have E₀ : (fun t=>w (t+(T+J))*r t/u (t+(T+J)))=(fun t=>C (σ t)) := by
      funext t
      rw [←eq]
      change W (σ t)*r t/Uu (σ t)=_
      have K := div_mul_cancel (a:=1) (Un (σ t))
      have H := rW t
      grind only
    rw [E₀]
    exact convergence_after_common_tail _ _ CL T
  have Gps t : 0<G (σ t) := Gp _ (by dsimp [σ,T];omega)
  have fW t : f t*W (σ t)=G (σ t)*v (σ t+J) := div_mul_cancel (Wn _)
  have fp t : 0<f t := (dual_positive_quantities_nonzero _ _ (mul_pos (Gps t) (vp _)) (wp _)).2.2.2
  have fratio : RealConverges (fun t=>w (t+(T+J))*f t/v (t+(T+J))) d := by
    have E₀ : (fun t=>w (t+(T+J))*f t/v (t+(T+J)))=(fun t=>G (σ t)) := by
      funext t
      rw [←eq]
      change W (σ t)*f t/v (σ t+J)=_
      have nz : v (σ t+J)≠0 := by have H:=vp (σ t+J);grind only
      have K := div_mul_cancel (a:=1) nz
      have H := fW t
      grind only
    rw [E₀]
    exact convergence_after_common_tail _ _ GL T
  refine ⟨T+J,fun t=>θ (σ t),fun t=>γ (σ t),r,f,rp,fp,ratio,fratio,?_,?_,
    convergence_after_common_tail _ _ Mθ T,convergence_after_common_tail _ _ Mγ T,?_⟩
  · intro t i
    rw [←eq];exact AB (σ t) (by dsimp [σ,T];omega) i
  · intro t i
    rw [←eq];exact BB (σ t) (by dsimp [σ,T];omega) i
  · intro t j
    rw [←eq]
    let t₀ := σ t
    let T' := t₀+J
    change coordinates (A T') (θ t₀) j+r t*coordinates (B T') (γ t₀) j+f t*Y T' j=0
    have H := congrFun (cz t₀) j
    unfold coordinates at H
    rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_partition] at H
    simp only [N,Fin.cases_zero,Fin.cases_succ,AwgnFieldProjection.joinVectors,Fin.addCases_left,Fin.addCases_right,U,V,target] at H
    change C t₀*(Uu t₀*coordinates (B T') (β T') j)+
      (G t₀*(v T'*Y T' j)+(finSum (fun i : Fin p=>D t₀ i*(uA T' i.succ*A T' i.succ j))+
       finSum (fun i : Fin q=>E t₀ i*(uB T' i.succ*B T' i.succ j))))=
      -(W t₀*coordinates (A T') (α T') j) at H
    unfold θ γ
    rw [simplex_perturbation_coordinates,simplex_perturbation_coordinates]
    let d := fun i : Fin p=>D t₀ i*uA T' i.succ/W t₀*A T' i.succ j
    let e' := fun i : Fin q=>e t₀ i*uB T' i.succ/Uu t₀*B T' i.succ j
    have AA : W t₀*finSum d=finSum (fun i : Fin p=>D t₀ i*(uA T' i.succ*A T' i.succ j)) := by
      rw [←AwgnFieldProjection.finSum_scale]
      congr 1
      funext i
      have F := div_mul_cancel (a:=D t₀ i*uA T' i.succ) (Wn t₀)
      dsimp [d];grind only
    have BB : (W t₀*r t)*finSum e'=finSum (fun i : Fin q=>E t₀ i*(uB T' i.succ*B T' i.succ j)) := by
      rw [←AwgnFieldProjection.finSum_scale]
      congr 1
      funext i
      have F := div_mul_cancel (a:=e t₀ i*uB T' i.succ) (Un t₀)
      have G := div_mul_cancel (a:=E t₀ i) (Cn t)
      have L := rW t
      change r t*W t₀=C t₀*Uu t₀ at L
      dsimp [e',e] at *
      grind only
    change coordinates (A T') (α T') j+finSum d+
      r t*(coordinates (B T') (β T') j+finSum e')+f t*Y T' j=0
    have rE := rW t
    change r t*W t₀=C t₀*Uu t₀ at rE
    have ef := fW t
    change f t*W t₀=G t₀*v T' at ef
    have Z : W t₀*(coordinates (A T') (α T') j+finSum d+
      r t*(coordinates (B T') (β T') j+finSum e')+f t*Y T' j)=0 := by grind only
    have inv := div_mul_cancel (a:=1) (Wn t₀)
    have P := congrArg (fun z:R=>(1/W t₀)*z) Z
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
