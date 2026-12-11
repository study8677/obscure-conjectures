import AWGNDualSimplexSingletonCenterSolve
import AWGNFiniteEnergyEmbedding
import AWGNCenteredSimplexWeightControl

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (mul_pos le_of_lt mul_le_mul_of_nonneg_left)

set_option maxHeartbeats 8000000 in
theorem dual_simplex_singleton_convex_balance_with_scale {a b d : Nat}
    (A : Nat→Fin (a+1)→Fin d→R) (B : Nat→Fin (b+1)→Fin d→R)
    (α IA : Nat→Fin (a+1)→R) (β IB : Nat→Fin (b+1)→R)
    (ap : ∀ t i,0<α t i) (bp : ∀ t i,0<β t i)
    (am : ∀ t,finSum (α t)=1) (bm : ∀ t,finSum (β t)=1)
    (w u : Nat→R) (wp : ∀ t,0<w t) (up : ∀ t,0<u t)
    (vA : Fin (a+1)→Fin d→R) (vB : Fin (b+1)→Fin d→R)
    (Y : Nat→Fin d→R) (y : Nat→R) (yp : ∀ t,0<y t)
    (xA xB xY : Fin d→R) (r₀ h₀ : R) (r₀p : 0<r₀) (h₀p : 0<h₀)
    (YL : ∀ j,RealConverges (fun t=>y t*Y t j) (xY j))
    (opp : ∀ j,xA j+r₀*xB j+h₀*xY j=0)
    (ind : CoordinateIndependent (Fin.cases xB
      (Fin.cases xY (Fin.addCases (fun i : Fin a=>vA i.succ) (fun i : Fin b=>vB i.succ)))))
    (NA : ∀ i,RealConverges (fun t=>IA t i/w t) 0)
    (NB : ∀ i,RealConverges (fun t=>IB t i/u t) 0)
    (FA : ∀ i,RealConverges (fun t=>IA t i/(w t*α t i)) 0)
    (FB : ∀ i,RealConverges (fun t=>IB t i/(u t*β t i)) 0)
    (LA : ∀ i j,RealConverges (fun t=>IA t i*A t i j) (vA i j))
    (LB : ∀ i j,RealConverges (fun t=>IB t i*B t i j) (vB i j))
    (MA : ∀ j,RealConverges (fun t=>w t*coordinates (A t) (α t) j) (xA j))
    (MB : ∀ j,RealConverges (fun t=>u t*coordinates (B t) (β t) j) (xB j)) :
    ∃ J : Nat,∃ θ : Nat→Fin (a+1)→R,∃ γ : Nat→Fin (b+1)→R,∃ lam0 mu0 nu0 : Nat→R,
      (∀ t,0<lam0 t ∧ 0<mu0 t ∧ 0<nu0 t ∧ lam0 t+mu0 t+nu0 t=1) ∧
      RealConverges (fun t=>w (t+J)*(mu0 t/lam0 t)/u (t+J)) r₀ ∧
      RealConverges (fun t=>w (t+J)*(nu0 t/lam0 t)/y (t+J)) h₀ ∧
      (∀ t,finSum (θ t)=lam0 t ∧ finSum (γ t)=mu0 t) ∧
      (∀ t i,0<θ t i ∧ lam0 t*α (t+J) i≤2*θ t i ∧ θ t i≤2*(lam0 t*α (t+J) i)) ∧
      (∀ t i,0<γ t i ∧ mu0 t*β (t+J) i≤2*γ t i ∧ γ t i≤2*(mu0 t*β (t+J) i)) ∧
      let E : Fin (((a+b)+1)+1)→Fin d→R := Fin.cases xB
        (Fin.cases xY (Fin.addCases (fun i : Fin a=>vA i.succ) (fun i : Fin b=>vB i.succ)))
      let Blend := fun t j=>coordinates (A (t+J)) (θ t) j+coordinates (B (t+J)) (γ t) j+nu0 t*Y (t+J) j
      (∀ t i,dot (E i) (Blend t)=0) ∧
        ∀ j,RealConverges (fun t=>(w (t+J)/lam0 t)*Blend t j) 0 := by
  obtain ⟨J,r,h,gA,gB,rL,hL,gAL,gBL,zero,sumL⟩ :=
    dual_simplex_singleton_center_solve A B α IA β IB w u wp up vA vB Y y xA xB xY r₀ h₀ YL opp ind NA NB LA LB MA MB
  let L := fun (Y : Nat→R) (c : R) (h : RealConverges Y c)=>convergence_after_common_tail Y c h J
  obtain ⟨I,Aok⟩ := simplex_centered_adjust_comparable_eventually
    (fun t=>α (t+J)) (fun t=>IA (t+J)) gA (fun t=>w (t+J)) (fun _=>1) 1 (by grind only)
    (fun t=>ap _) (fun _=>wp _) (fun i=>L _ _ (NA i)) (fun i=>L _ _ (FA i)) gAL (limit_const 1)
  obtain ⟨K,Bok⟩ := simplex_centered_adjust_comparable_eventually
    (fun t=>β (t+J)) (fun t=>IB (t+J)) gB (fun t=>u (t+J)) r r₀ r₀p
    (fun t=>bp _) (fun _=>up _) (fun i=>L _ _ (NB i)) (fun i=>L _ _ (FB i)) gBL rL
  obtain ⟨Ih,Hh⟩ := limit_strict_positive_eventually hL h₀p
  let j₀ := I+K+Ih
  let η t := t+j₀
  let τ t := η t+J
  let D t := u (τ t)/w (τ t)
  let Aadj t := simplexCenteredAdjust (α (τ t)) (IA (τ t)) (gA (η t)) (w (τ t)) 1
  let Badj t := simplexCenteredAdjust (β (τ t)) (IB (τ t)) (gB (η t)) (u (τ t)) (r (η t))
  let q t := D t*r (η t)
  let G t := y (τ t)/w (τ t)
  let qY t := G t*h (η t)
  let l t := (1:R)/(1+q t+qY t)
  let m t := l t*q t
  let nu t := l t*qY t
  let θ t i := l t*Aadj t i
  let γ t i := (l t*D t)*Badj t i
  have ar t := (Aok (η t) (by dsimp [η,j₀];omega)).2
  have br t := Bok (η t) (by dsimp [η,j₀];omega)
  have Dp t : 0<D t :=
    (dual_positive_quantities_nonzero _ _ (up (τ t)) (wp (τ t))).2.2.2
  have qp t := mul_pos (Dp t) (br t).1
  have Gp t : 0<G t :=
    (dual_positive_quantities_nonzero _ _ (yp (τ t)) (wp (τ t))).2.2.2
  have qYp t : 0<qY t := mul_pos (Gp t) (Hh (η t) (by dsimp [η,j₀];omega))
  have lp t : 0<l t := inverse_positive_of_positive _ (by have H:=qp t;have G:=qYp t;grind only)
  have mp t : 0<m t := mul_pos (lp t) (qp t)
  have np t : 0<nu t := mul_pos (lp t) (qYp t)
  have lm t : l t+m t+nu t=1 := by
    have H := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show 1+q t+qY t≠0 by have H:=qp t;have G:=qYp t;grind only)
    change l t*(1+q t+qY t)=1 at H
    unfold m nu
    grind only
  have Id t : w (τ t)*(m t/l t)/u (τ t)=r (η t) := by
    have L := AwgnFieldToolkit.div_mul_cancel (a:=m t) (show l t≠0 by have H:=lp t;grind only)
    have U := AwgnFieldToolkit.div_mul_cancel (a:=w (τ t)*(m t/l t))
      (show u (τ t)≠0 by have H:=up (τ t);grind only)
    have X := AwgnFieldToolkit.div_mul_cancel (a:=u (τ t))
      (show w (τ t)≠0 by have H:=wp (τ t);grind only)
    change D t*w (τ t)=u (τ t) at X
    have Ml : m t/l t=q t := by
      have Z : (m t/l t-q t)*l t=0 := by unfold m at *;grind only
      have C := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show l t≠0 by have H:=lp t;grind only)
      have P := congrArg (fun x:R=>x*(1/l t)) Z
      grind only
    rw [Ml] at U ⊢
    have Z : (w (τ t)*q t/u (τ t)-r (η t))*u (τ t)=0 := by unfold q at *;grind only
    have C := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show u (τ t)≠0 by have H:=up (τ t);grind only)
    have P := congrArg (fun x:R=>x*(1/u (τ t))) Z
    grind only
  have IdY t : w (τ t)*(nu t/l t)/y (τ t)=h (η t) := by
    have L := AwgnFieldToolkit.div_mul_cancel (a:=m t) (show l t≠0 by have H:=lp t;grind only)
    have U := AwgnFieldToolkit.div_mul_cancel (a:=w (τ t)*(nu t/l t))
      (show y (τ t)≠0 by have H:=yp (τ t);grind only)
    have X := AwgnFieldToolkit.div_mul_cancel (a:=y (τ t))
      (show w (τ t)≠0 by have H:=wp (τ t);grind only)
    change G t*w (τ t)=y (τ t) at X
    have Ml : nu t/l t=qY t := by
      have Z : (nu t/l t-qY t)*l t=0 := by unfold nu at *;grind only
      have C := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show l t≠0 by have H:=lp t;grind only)
      have P := congrArg (fun x:R=>x*(1/l t)) Z
      grind only
    rw [Ml] at U ⊢
    have Z : (w (τ t)*qY t/y (τ t)-h (η t))*y (τ t)=0 := by unfold qY at *;grind only
    have C := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show y (τ t)≠0 by have H:=yp (τ t);grind only)
    have P := congrArg (fun x:R=>x*(1/y (τ t))) Z
    grind only
  have Tshift t : τ t=t+(j₀+J) := by dsimp [τ,η];omega
  refine ⟨j₀+J,θ,γ,l,m,nu,fun t=>⟨lp t,mp t,np t,lm t⟩,?_,?_,?_,?_,?_,?_⟩
  · simpa only [←Tshift,Id] using convergence_after_common_tail _ _ rL j₀
  · simpa only [←Tshift,IdY] using convergence_after_common_tail _ _ hL j₀
  · intro t
    have AS : finSum (Aadj t)=1 := simplex_centered_adjust_sum _ _ _ _ _ (wp _) (am _)
    have BS : finSum (Badj t)=r (η t) := simplex_centered_adjust_sum _ _ _ _ _ (up _) (bm _)
    simp only [θ,γ,AwgnFieldProjection.finSum_scale,AS,BS]
    unfold m q
    grind only
  · intro t i
    obtain ⟨p,lo,hi⟩ := ar t i
    have L := mul_le_mul_of_nonneg_left lo (le_of_lt (lp t))
    have U := mul_le_mul_of_nonneg_left hi (le_of_lt (lp t))
    refine ⟨mul_pos (lp t) p,?_,?_⟩ <;> rw [←Tshift] <;> dsimp only [θ] <;> grind only
  · intro t i
    obtain ⟨p,lo,hi⟩ := (br t).2 i
    have pos := mul_pos (lp t) (Dp t)
    have L := mul_le_mul_of_nonneg_left lo (le_of_lt pos)
    have U := mul_le_mul_of_nonneg_left hi (le_of_lt pos)
    refine ⟨mul_pos pos p,?_,?_⟩ <;> rw [←Tshift] <;> dsimp only [γ,m,q] <;> grind only
  · intro E Blend
    let YC t j := simplexCenterColumns (A (τ t)) (α (τ t)) (IA (τ t)) j
    let Z t j := simplexCenterColumns (B (τ t)) (β (τ t)) (IB (τ t)) j
    let P t j := w (τ t)*coordinates (A (τ t)) (α (τ t)) j +
      r (η t)*u (τ t)*coordinates (B (τ t)) (β (τ t)) j+h (η t)*y (τ t)*Y (τ t) j+
      coordinates (YC t) (gA (η t)) j+coordinates (Z t) (gB (η t)) j
    have Eq t : Blend t=(fun j=>(l t/w (τ t))*P t j) := by
      change (fun j=>coordinates (A (t+(j₀+J))) (θ t) j+coordinates (B (t+(j₀+J))) (γ t) j+
        nu t*Y (t+(j₀+J)) j)=_
      rw [←Tshift]
      funext j
      have HA := simplex_centered_adjust_coordinates (A (τ t)) (α (τ t)) (IA (τ t))
        (gA (η t)) (w (τ t)) 1 (wp _) j
      have HB := simplex_centered_adjust_coordinates (B (τ t)) (β (τ t)) (IB (τ t))
        (gB (η t)) (u (τ t)) (r (η t)) (up _) j
      have Hw := AwgnFieldToolkit.div_mul_cancel (a:=l t) (show w (τ t)≠0 by have H:=wp (τ t);grind only)
      have Hd := AwgnFieldToolkit.div_mul_cancel (a:=u (τ t)) (show w (τ t)≠0 by have H:=wp (τ t);grind only)
      change D t*w (τ t)=u (τ t) at Hd
      change w (τ t)*coordinates (A (τ t)) (Aadj t) j = _ at HA
      change u (τ t)*coordinates (B (τ t)) (Badj t) j = _ at HB
      simp only [θ,γ,AwgnFieldProjection.coordinates_scale]
      change _ = (l t/w (τ t))*(w (τ t)*coordinates (A (τ t)) (α (τ t)) j+
        r (η t)*u (τ t)*coordinates (B (τ t)) (β (τ t)) j+h (η t)*y (τ t)*Y (τ t) j+
        coordinates (YC t) (gA (η t)) j+coordinates (Z t) (gB (η t)) j)
      change _ = 1*(w (τ t)*coordinates (A (τ t)) (α (τ t)) j)+coordinates (YC t) (gA (η t)) j at HA
      change _ = r (η t)*(u (τ t)*coordinates (B (τ t)) (β (τ t)) j)+coordinates (Z t) (gB (η t)) j at HB
      have HJ := congrArg (fun z:R=>z*(l t/w (τ t))) HB
      have HK := congrArg (fun z:R=>z*(l t/w (τ t))) HA
      have C := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show w (τ t)≠0 by have H:=wp (τ t);grind only)
      have Px : (l t/w (τ t))*u (τ t)=l t*D t := by
        have Z0 : ((l t/w (τ t))*u (τ t)-l t*D t)*w (τ t)=0 := by grind only
        have G := congrArg (fun z:R=>z*(1/w (τ t))) Z0
        grind only
      have Hg := AwgnFieldToolkit.div_mul_cancel (a:=y (τ t)) (show w (τ t)≠0 by have H:=wp (τ t);grind only)
      change G t*w (τ t)=y (τ t) at Hg
      have Py : (l t/w (τ t))*y (τ t)=l t*G t := by
        have Z0 : ((l t/w (τ t))*y (τ t)-l t*G t)*w (τ t)=0 := by grind only
        have J1 := congrArg (fun z:R=>z*(1/w (τ t))) Z0
        grind only
      unfold nu qY
      grind only
    constructor
    · intro t i
      have H : dot (E i) (P t)=0 := zero (η t) i
      rw [Eq t,dot_scale_right_real,H,AwgnFieldToolkit.mul_zero]
    · intro j
      have L : RealConverges (fun t=>P t j) 0 := convergence_after_common_tail _ _ (sumL j) j₀
      have G t : (w (t+(j₀+J))/l t)*Blend t j=P t j := by
        rw [←Tshift,Eq t]
        have a := AwgnFieldToolkit.div_mul_cancel (a:=w (τ t)) (show l t≠0 by have H:=lp t;grind only)
        have b := AwgnFieldToolkit.div_mul_cancel (a:=l t) (show w (τ t)≠0 by have H:=wp (τ t);grind only)
        have c := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show w (τ t)≠0 by have H:=wp (τ t);grind only)
        have h : ((w (τ t)/l t)*(l t/w (τ t))-1)*w (τ t)=0 := by grind only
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
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a} in {name}"
      n := n+1
  logInfo m!"audited {n} local declarations"
