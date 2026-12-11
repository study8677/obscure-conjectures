import AWGNGeneralPhysicalOppositeTransfer
import AWGNDualSimplexGuardFamilyCenterSolve
import AWGNCenteredSimplexWeightControl

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent joinVectors)
open AwgnFieldToolkit (mul_pos le_of_lt mul_le_mul_of_nonneg_left)

set_option maxHeartbeats 12000000 in
theorem dual_simplex_guard_family_convex_balance {a b g d : Nat}
    (A : Nat→Fin (a+1)→Fin d→R) (B : Nat→Fin (b+1)→Fin d→R)
    (α IA : Nat→Fin (a+1)→R) (β IB : Nat→Fin (b+1)→R)
    (ap : ∀ t i,0<α t i) (bp : ∀ t i,0<β t i)
    (am : ∀ t,finSum (α t)=1) (bm : ∀ t,finSum (β t)=1)
    (w u : Nat→R) (wp : ∀ t,0<w t) (up : ∀ t,0<u t)
    (vA : Fin (a+1)→Fin d→R) (vB : Fin (b+1)→Fin d→R)
    (Y : Nat→Fin g→Fin d→R) (vY : Fin g→Fin d→R) (y : Nat→Fin g→R) (yp : ∀ t j,0<y t j)
    (xA xB : Fin d→R) (r₀ : R) (c₀ : Fin g→R) (rp : 0<r₀) (cp : ∀ j,0<c₀ j)
    (YL : ∀ i j,RealConverges (fun t=>y t i*Y t i j) (vY i j))
    (opp : ∀ j,xA j+r₀*xB j+coordinates vY c₀ j=0)
    (ind : CoordinateIndependent (Fin.cases xB (joinVectors vY
      (joinVectors (fun i : Fin a=>vA i.succ) (fun i : Fin b=>vB i.succ)))))
    (NA : ∀ i,RealConverges (fun t=>IA t i/w t) 0)
    (NB : ∀ i,RealConverges (fun t=>IB t i/u t) 0)
    (FA : ∀ i,RealConverges (fun t=>IA t i/(w t*α t i)) 0)
    (FB : ∀ i,RealConverges (fun t=>IB t i/(u t*β t i)) 0)
    (LA : ∀ i j,RealConverges (fun t=>IA t i*A t i j) (vA i j))
    (LB : ∀ i j,RealConverges (fun t=>IB t i*B t i j) (vB i j))
    (MA : ∀ j,RealConverges (fun t=>w t*coordinates (A t) (α t) j) (xA j))
    (MB : ∀ j,RealConverges (fun t=>u t*coordinates (B t) (β t) j) (xB j)) :
    ∃ J : Nat,∃ θ : Nat→Fin (a+1)→R,∃ η : Nat→Fin (b+1)→R,∃ lam μ : Nat→R,∃ ν : Nat→Fin g→R,
      (∀ t,0<lam t ∧ 0<μ t ∧ (∀ i,0<ν t i) ∧ lam t+μ t+finSum (ν t)=1) ∧
      RealConverges (fun t=>w (t+J)*(μ t/lam t)/u (t+J)) r₀ ∧
      (∀ i,RealConverges (fun t=>w (t+J)*(ν t i/lam t)/y (t+J) i) (c₀ i)) ∧
      (∀ t,finSum (θ t)=lam t ∧ finSum (η t)=μ t) ∧
      (∀ t i,0<θ t i ∧ lam t*α (t+J) i≤2*θ t i ∧ θ t i≤2*(lam t*α (t+J) i)) ∧
      (∀ t i,0<η t i ∧ μ t*β (t+J) i≤2*η t i ∧ η t i≤2*(μ t*β (t+J) i)) ∧
      let E : Fin ((g+(a+b))+1)→Fin d→R := Fin.cases xB (joinVectors vY
        (joinVectors (fun i : Fin a=>vA i.succ) (fun i : Fin b=>vB i.succ)))
      let Blend := fun t j=>coordinates (A (t+J)) (θ t) j+coordinates (B (t+J)) (η t) j+
        coordinates (Y (t+J)) (ν t) j
      (∀ t i,dot (E i) (Blend t)=0) ∧
        ∀ j,RealConverges (fun t=>(w (t+J)/lam t)*Blend t j) 0 := by
  obtain ⟨J,r,c,gA,gB,rL,cL,gAL,gBL,zero,sumL⟩ :=
    dual_simplex_guard_family_center_solve A B α IA β IB w u wp up vA vB Y vY y xA xB r₀ c₀ YL opp ind NA NB LA LB MA MB
  let L := fun (Y : Nat→R) (c : R) (h : RealConverges Y c)=>convergence_after_common_tail Y c h J
  obtain ⟨I,Aok⟩ := simplex_centered_adjust_comparable_eventually
    (fun t=>α (t+J)) (fun t=>IA (t+J)) gA (fun t=>w (t+J)) (fun _=>1) 1 (by grind only)
    (fun t=>ap _) (fun _=>wp _) (fun i=>L _ _ (NA i)) (fun i=>L _ _ (FA i)) gAL (limit_const 1)
  obtain ⟨K,Bok⟩ := simplex_centered_adjust_comparable_eventually
    (fun t=>β (t+J)) (fun t=>IB (t+J)) gB (fun t=>u (t+J)) r r₀ rp
    (fun t=>bp _) (fun _=>up _) (fun i=>L _ _ (NB i)) (fun i=>L _ _ (FB i)) gBL rL
  obtain ⟨N,cN⟩ := general_finite_common_tail (fun t (i : Fin g)=>0<c t i)
    (fun i=>limit_strict_positive_eventually (cL i) (cp i))
  let n := I+K+N
  let idx t := t+n
  let τ t := idx t+J
  let q t := (u (τ t)/w (τ t))*r (idx t)
  let qY t i := (y (τ t) i/w (τ t))*c (idx t) i
  let la t := (1:R)/(1+q t+finSum (qY t))
  let mu t := la t*q t
  let nu t i := la t*qY t i
  let aadj t := simplexCenteredAdjust (α (τ t)) (IA (τ t)) (gA (idx t)) (w (τ t)) 1
  let badj t := simplexCenteredAdjust (β (τ t)) (IB (τ t)) (gB (idx t)) (u (τ t)) (r (idx t))
  let a' t i := la t*aadj t i
  let b' t i := (la t*(u (τ t)/w (τ t)))*badj t i
  have aa t := (Aok (idx t) (by dsimp [idx,n];omega)).2
  have bb t := Bok (idx t) (by dsimp [idx,n];omega)
  have dp t : 0<u (τ t)/w (τ t) := (dual_positive_quantities_nonzero _ _ (up _) (wp _)).2.2.2
  have qp t : 0<q t := mul_pos (dp t) (bb t).1
  have gy t i : 0<qY t i := mul_pos ((dual_positive_quantities_nonzero _ _ (yp _ i) (wp _)).2.2.2)
    (cN (idx t) (by dsimp [idx,n];omega) i)
  have nfin t : 0≤finSum (qY t) := AwgnFieldProjection.finSum_nonneg _ (fun i=>le_of_lt (gy t i))
  have lp t : 0<la t := inverse_positive_of_positive _ (by have a:=qp t;have b:=nfin t;grind only)
  have mp t := mul_pos (lp t) (qp t)
  have np t i := mul_pos (lp t) (gy t i)
  have mass t : la t+mu t+finSum (nu t)=1 := by
    change la t+mu t+finSum (fun i=>la t*qY t i)=1
    rw [AwgnFieldProjection.finSum_scale]
    have H := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show 1+q t+finSum (qY t)≠0 by have a:=qp t;have b:=nfin t;grind only)
    change la t*(1+q t+finSum (qY t))=1 at H
    dsimp only [mu]
    grind only
  have factor t X V (xp : 0<X) : w (τ t)*((la t*((X/w (τ t))*V))/la t)/X=V := by
    have ln : la t≠0 := by have h:=lp t;grind only
    have wn : w (τ t)≠0 := by have h:=wp (τ t);grind only
    have xn : X≠0 := by grind only
    let S := X/w (τ t)*V
    have h0 : la t*S/la t=S := by
      have q := AwgnFieldToolkit.div_mul_cancel (a:=la t*S) ln
      have inv := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) ln
      have H := congrArg (fun v:R=>v*(1/la t)) q
      grind only
    change w (τ t)*(la t*S/la t)/X=V
    rw [h0]
    have q := AwgnFieldToolkit.div_mul_cancel (a:=X) wn
    have r := AwgnFieldToolkit.div_mul_cancel (a:=w (τ t)*S) xn
    have z := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) xn
    have H := congrArg (fun v:R=>v*(1/X)) r
    dsimp [S] at *
    grind only
  have re t : w (τ t)*(mu t/la t)/u (τ t)=r (idx t) :=
    factor t _ _ (up _)
  have ge t i : w (τ t)*(nu t i/la t)/y (τ t) i=c (idx t) i :=
    factor t _ _ (yp _ _)
  have shift t : τ t=t+(n+J) := by dsimp [τ,idx];omega
  refine ⟨n+J,a',b',la,mu,nu,(fun t=>⟨lp t,mp t,np t,mass t⟩),?_,?_,?_,?_,?_,?_⟩
  · simpa only [←shift,re,idx] using convergence_after_common_tail _ _ rL n
  · intro i
    simpa only [←shift,ge,idx] using convergence_after_common_tail _ _ (cL i) n
  · intro t
    have A := simplex_centered_adjust_sum (α (τ t)) (IA (τ t)) (gA (idx t)) (w (τ t)) 1 (wp _) (am _)
    have B := simplex_centered_adjust_sum (β (τ t)) (IB (τ t)) (gB (idx t)) (u (τ t)) (r (idx t)) (up _) (bm _)
    simp only [a',b',AwgnFieldProjection.finSum_scale,aadj,badj,A,B,Lean.Grind.Semiring.mul_one]
    dsimp [mu,q]
    grind only
  · intro t i
    obtain ⟨p,lo,hi⟩ := aa t i
    have L := mul_le_mul_of_nonneg_left lo (le_of_lt (lp t))
    have U := mul_le_mul_of_nonneg_left hi (le_of_lt (lp t))
    refine ⟨mul_pos (lp t) p,?_,?_⟩ <;> rw [←shift] <;> dsimp only [a'] <;> grind only
  · intro t i
    obtain ⟨p,lo,hi⟩ := (bb t).2 i
    have pos := mul_pos (lp t) (dp t)
    have L := mul_le_mul_of_nonneg_left lo (le_of_lt pos)
    have U := mul_le_mul_of_nonneg_left hi (le_of_lt pos)
    refine ⟨mul_pos pos p,?_,?_⟩ <;> rw [←shift] <;> dsimp only [b',mu,q] <;> grind only
  · intro E Blend
    let YA t := simplexCenterColumns (A (τ t)) (α (τ t)) (IA (τ t))
    let YB t := simplexCenterColumns (B (τ t)) (β (τ t)) (IB (τ t))
    let YC := fun t j k=>y (τ t) j*Y (τ t) j k
    let P := fun t j=>w (τ t)*coordinates (A (τ t)) (α (τ t)) j+
      r (idx t)*u (τ t)*coordinates (B (τ t)) (β (τ t)) j + coordinates (YC t) (c (idx t)) j+
      coordinates (YA t) (gA (idx t)) j+coordinates (YB t) (gB (idx t)) j
    have pair t X : (la t/w (τ t))*X=la t*(X/w (τ t)) := by
      have h0 := AwgnFieldToolkit.div_mul_cancel (a:=la t) (show w (τ t)≠0 by have h:=wp (τ t);grind only)
      have h1 := AwgnFieldToolkit.div_mul_cancel (a:=X) (show w (τ t)≠0 by have h:=wp (τ t);grind only)
      have h2 := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show w (τ t)≠0 by have h:=wp (τ t);grind only)
      have eq : (((la t/w (τ t))*X)-la t*(X/w (τ t)))*w (τ t)=0 := by grind only
      have e := congrArg (fun a:R=>a*(1/w (τ t))) eq
      grind only
    have nuEq t j : coordinates (Y (τ t)) (nu t) j=(la t/w (τ t))*coordinates (YC t) (c (idx t)) j := by
      have eq := congrFun (AwgnFieldProjection.coordinates_scale (YC t) (la t/w (τ t)) (c (idx t))) j
      rw [←eq]
      unfold coordinates
      apply congrArg finSum
      funext i
      dsimp [nu,qY,YC]
      have H := pair t (y (τ t) i)
      grind only
    have eq t : Blend t=(fun j=>(la t/w (τ t))*P t j) := by
      change (fun j=>coordinates (A (t+(n+J))) (a' t) j+coordinates (B (t+(n+J))) (b' t) j+
        coordinates (Y (t+(n+J))) (nu t) j)=_
      rw [←shift]
      funext j
      have HA := simplex_centered_adjust_coordinates (A (τ t)) (α (τ t)) (IA (τ t)) (gA (idx t)) (w (τ t)) 1 (wp _) j
      have HB := simplex_centered_adjust_coordinates (B (τ t)) (β (τ t)) (IB (τ t)) (gB (idx t)) (u (τ t)) (r (idx t)) (up _) j
      change w (τ t)*coordinates (A (τ t)) (aadj t) j=1*(w (τ t)*coordinates (A (τ t)) (α (τ t)) j)+coordinates (YA t) (gA (idx t)) j at HA
      change u (τ t)*coordinates (B (τ t)) (badj t) j=r (idx t)*(u (τ t)*coordinates (B (τ t)) (β (τ t)) j)+coordinates (YB t) (gB (idx t)) j at HB
      simp only [a',b',AwgnFieldProjection.coordinates_scale,nuEq]
      have Hw := AwgnFieldToolkit.div_mul_cancel (a:=la t) (show w (τ t)≠0 by have h:=wp (τ t);grind only)
      have HH := pair t (u (τ t))
      have HJ := congrArg (fun z:R=>z*(la t/w (τ t))) HB
      have HK := congrArg (fun z:R=>z*(la t/w (τ t))) HA
      dsimp only [P]
      grind only
    constructor
    · intro t i
      have z : dot (E i) (P t)=0 := zero (idx t) i
      rw [eq,dot_scale_right_real,z,AwgnFieldToolkit.mul_zero]
    · intro j
      have L : RealConverges (fun t=>P t j) 0 := convergence_after_common_tail _ _ (sumL j) n
      have G t : (w (t+(n+J))/la t)*Blend t j=P t j := by
        rw [←shift,eq]
        have a := AwgnFieldToolkit.div_mul_cancel (a:=w (τ t)) (show la t≠0 by have H:=lp t;grind only)
        have b := AwgnFieldToolkit.div_mul_cancel (a:=la t) (show w (τ t)≠0 by have H:=wp (τ t);grind only)
        have c := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show w (τ t)≠0 by have H:=wp (τ t);grind only)
        have h : ((w (τ t)/la t)*(la t/w (τ t))-1)*w (τ t)=0 := by grind only
        have x := congrArg (fun z:R=>z*(1/w (τ t))) h
        grind only
      simpa only [G] using L

end AwgnCompletion
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut n : Nat := 0
  for (name,info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "local axiom: {name}"
      for a in ←Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
