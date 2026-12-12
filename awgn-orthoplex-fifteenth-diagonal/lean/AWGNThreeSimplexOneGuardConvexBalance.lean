import AWGNThreeSimplexOneGuardCenterSolve
import AWGNFiniteEnergyEmbedding
import AWGNCenteredSimplexWeightControl

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (mul_pos le_of_lt mul_le_mul_of_nonneg_left)

set_option maxHeartbeats 8000000 in
theorem three_simplex_one_guard_convex_balance {a b c d : Nat}
    (A : Nat→Fin (a+1)→Fin d→R) (B : Nat→Fin (b+1)→Fin d→R)
    (α IA : Nat→Fin (a+1)→R) (β IB : Nat→Fin (b+1)→R)
    (ap : ∀ t i,0<α t i) (bp : ∀ t i,0<β t i)
    (am : ∀ t,finSum (α t)=1) (bm : ∀ t,finSum (β t)=1)
    (w u : Nat→R) (wp : ∀ t,0<w t) (up : ∀ t,0<u t)
    (vA : Fin (a+1)→Fin d→R) (vB : Fin (b+1)→Fin d→R)
    (Y : Nat→Fin (c+1)→Fin d→R) (δ IC : Nat→Fin (c+1)→R) (y : Nat→R) (yp : ∀ t,0<y t)
    (dp : ∀ t i,0<δ t i) (dm : ∀ t,finSum (δ t)=1) (vC : Fin (c+1)→Fin d→R)
    (xA xB xY : Fin d→R) (r₀ h₀ : R) (r₀p : 0<r₀) (h₀p : 0<h₀)
    (Gd : Nat→Fin d→R) (vg : Nat→R) (vgp : ∀ t,0<vg t) (xG : Fin d→R) (g₀ : R) (g₀p : 0<g₀)
    (GL : ∀ j,RealConverges (fun t=>vg t*Gd t j) (xG j))
    (YL : ∀ j,RealConverges (fun t=>y t*coordinates (Y t) (δ t) j) (xY j))
    (NC : ∀ i,RealConverges (fun t=>IC t i/y t) 0)
    (FC : ∀ i,RealConverges (fun t=>IC t i/(y t*δ t i)) 0)
    (LC : ∀ i j,RealConverges (fun t=>IC t i*Y t i j) (vC i j))
    (opp : ∀ j,xA j+r₀*xB j+h₀*xY j+g₀*xG j=0)
    (ind : CoordinateIndependent (Fin.cases xB
      (Fin.cases xY (Fin.cases xG (Fin.addCases (Fin.addCases (fun i : Fin a=>vA i.succ) (fun i : Fin b=>vB i.succ)) (fun i : Fin c=>vC i.succ))))))
    (NA : ∀ i,RealConverges (fun t=>IA t i/w t) 0)
    (NB : ∀ i,RealConverges (fun t=>IB t i/u t) 0)
    (FA : ∀ i,RealConverges (fun t=>IA t i/(w t*α t i)) 0)
    (FB : ∀ i,RealConverges (fun t=>IB t i/(u t*β t i)) 0)
    (LA : ∀ i j,RealConverges (fun t=>IA t i*A t i j) (vA i j))
    (LB : ∀ i j,RealConverges (fun t=>IB t i*B t i j) (vB i j))
    (MA : ∀ j,RealConverges (fun t=>w t*coordinates (A t) (α t) j) (xA j))
    (MB : ∀ j,RealConverges (fun t=>u t*coordinates (B t) (β t) j) (xB j)) :
    ∃ J : Nat,∃ θ : Nat→Fin (a+1)→R,∃ γ : Nat→Fin (b+1)→R,∃ ηw : Nat→Fin (c+1)→R,∃ lam0 mu0 nu0 ga0 : Nat→R,
      (∀ t,0<lam0 t ∧ 0<mu0 t ∧ 0<nu0 t ∧ 0<ga0 t ∧ lam0 t+mu0 t+nu0 t+ga0 t=1) ∧
      RealConverges (fun t=>w (t+J)*(mu0 t/lam0 t)/u (t+J)) r₀ ∧
      RealConverges (fun t=>w (t+J)*(nu0 t/lam0 t)/y (t+J)) h₀ ∧
      RealConverges (fun t=>w (t+J)*(ga0 t/lam0 t)/vg (t+J)) g₀ ∧
      (∀ t,finSum (θ t)=lam0 t ∧ finSum (γ t)=mu0 t ∧ finSum (ηw t)=nu0 t) ∧
      (∀ t i,0<θ t i ∧ lam0 t*α (t+J) i≤2*θ t i ∧ θ t i≤2*(lam0 t*α (t+J) i)) ∧
      (∀ t i,0<γ t i ∧ mu0 t*β (t+J) i≤2*γ t i ∧ γ t i≤2*(mu0 t*β (t+J) i)) ∧
      (∀ t i,0<ηw t i ∧ nu0 t*δ (t+J) i≤2*ηw t i ∧ ηw t i≤2*(nu0 t*δ (t+J) i)) ∧
      let E : Fin (((((a+b)+c)+1)+1)+1)→Fin d→R := Fin.cases xB
        (Fin.cases xY (Fin.cases xG (Fin.addCases (Fin.addCases (fun i : Fin a=>vA i.succ) (fun i : Fin b=>vB i.succ)) (fun i : Fin c=>vC i.succ))))
      ∀ t i,dot (E i)
        (fun j=>coordinates (A (t+J)) (θ t) j+coordinates (B (t+J)) (γ t) j+coordinates (Y (t+J)) (ηw t) j+ga0 t*Gd (t+J) j)=0 := by
  obtain ⟨J,r,h,g,gA,gB,gC,rL,hL,gL,gAL,gBL,gCL,zero,_⟩ :=
    three_simplex_one_guard_center_solve A B α IA β IB w u wp up vA vB Y δ IC y yp vC xA xB xY r₀ h₀ Gd vg xG g₀ GL YL NC LC opp ind NA NB LA LB MA MB
  let L := fun (Y : Nat→R) (c : R) (h : RealConverges Y c)=>convergence_after_common_tail Y c h J
  obtain ⟨I,Aok⟩ := simplex_centered_adjust_comparable_eventually
    (fun t=>α (t+J)) (fun t=>IA (t+J)) gA (fun t=>w (t+J)) (fun _=>1) 1 (by grind only)
    (fun t=>ap _) (fun _=>wp _) (fun i=>L _ _ (NA i)) (fun i=>L _ _ (FA i)) gAL (limit_const 1)
  obtain ⟨K,Bok⟩ := simplex_centered_adjust_comparable_eventually
    (fun t=>β (t+J)) (fun t=>IB (t+J)) gB (fun t=>u (t+J)) r r₀ r₀p
    (fun t=>bp _) (fun _=>up _) (fun i=>L _ _ (NB i)) (fun i=>L _ _ (FB i)) gBL rL
  obtain ⟨M,Cok⟩ := simplex_centered_adjust_comparable_eventually
    (fun t=>δ (t+J)) (fun t=>IC (t+J)) gC (fun t=>y (t+J)) h h₀ h₀p
    (fun t=>dp _) (fun _=>yp _) (fun i=>L _ _ (NC i)) (fun i=>L _ _ (FC i)) gCL hL
  obtain ⟨N,GN⟩ := limit_strict_positive_eventually gL g₀p
  let j₀ := I+K+M+N
  let η t := t+j₀
  let τ t := η t+J
  let D t := u (τ t)/w (τ t)
  let Aadj t := simplexCenteredAdjust (α (τ t)) (IA (τ t)) (gA (η t)) (w (τ t)) 1
  let Badj t := simplexCenteredAdjust (β (τ t)) (IB (τ t)) (gB (η t)) (u (τ t)) (r (η t))
  let Cadj t := simplexCenteredAdjust (δ (τ t)) (IC (τ t)) (gC (η t)) (y (τ t)) (h (η t))
  let q t := D t*r (η t)
  let G t := y (τ t)/w (τ t)
  let qY t := G t*h (η t)
  let GD t := vg (τ t)/w (τ t)
  let qD t := GD t*g (η t)
  let l t := (1:R)/(1+q t+qY t+qD t)
  let m t := l t*q t
  let nu t := l t*qY t
  let ga t := l t*qD t
  let θ t i := l t*Aadj t i
  let γ t i := (l t*D t)*Badj t i
  let ζ t i := (l t*G t)*Cadj t i
  have ar t := (Aok (η t) (by dsimp [η,j₀];omega)).2
  have br t := Bok (η t) (by dsimp [η,j₀];omega)
  have cr t := Cok (η t) (by dsimp [η,j₀];omega)
  have Dp t : 0<D t :=
    (dual_positive_quantities_nonzero _ _ (up (τ t)) (wp (τ t))).2.2.2
  have qp t := mul_pos (Dp t) (br t).1
  have Gp t : 0<G t :=
    (dual_positive_quantities_nonzero _ _ (yp (τ t)) (wp (τ t))).2.2.2
  have qYp t : 0<qY t := mul_pos (Gp t) (cr t).1
  have GDp t : 0<GD t := (dual_positive_quantities_nonzero _ _ (vgp (τ t)) (wp (τ t))).2.2.2
  have qDp t : 0<qD t := mul_pos (GDp t) (GN (η t) (by dsimp [η,j₀];omega))
  have lp t : 0<l t := inverse_positive_of_positive _ (by have H:=qp t;have G:=qYp t;have D:=qDp t;grind only)
  have gap t : 0<ga t := mul_pos (lp t) (qDp t)
  have mp t : 0<m t := mul_pos (lp t) (qp t)
  have np t : 0<nu t := mul_pos (lp t) (qYp t)
  have lm t : l t+m t+nu t+ga t=1 := by
    have H := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show 1+q t+qY t+qD t≠0 by have H:=qp t;have G:=qYp t;have D:=qDp t;grind only)
    change l t*(1+q t+qY t+qD t)=1 at H
    unfold m nu ga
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
  have IdG t : w (τ t)*(ga t/l t)/vg (τ t)=g (η t) := by
    have L := AwgnFieldToolkit.div_mul_cancel (a:=ga t) (show l t≠0 by have H:=lp t;grind only)
    have U := AwgnFieldToolkit.div_mul_cancel (a:=w (τ t)*(ga t/l t))
      (show vg (τ t)≠0 by have H:=vgp (τ t);grind only)
    have X := AwgnFieldToolkit.div_mul_cancel (a:=vg (τ t))
      (show w (τ t)≠0 by have H:=wp (τ t);grind only)
    change GD t*w (τ t)=vg (τ t) at X
    have Ml : ga t/l t=qD t := by
      have Z : (ga t/l t-qD t)*l t=0 := by unfold ga at *;grind only
      have C := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show l t≠0 by have H:=lp t;grind only)
      have P := congrArg (fun x:R=>x*(1/l t)) Z
      grind only
    rw [Ml] at U ⊢
    have Z : (w (τ t)*qD t/vg (τ t)-g (η t))*vg (τ t)=0 := by unfold qD at *;grind only
    have C := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (show vg (τ t)≠0 by have H:=vgp (τ t);grind only)
    have P := congrArg (fun x:R=>x*(1/vg (τ t))) Z
    grind only
  have Tshift t : τ t=t+(j₀+J) := by dsimp [τ,η];omega
  refine ⟨j₀+J,θ,γ,ζ,l,m,nu,ga,fun t=>⟨lp t,mp t,np t,gap t,lm t⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [←Tshift,Id] using convergence_after_common_tail _ _ rL j₀
  · simpa only [←Tshift,IdY] using convergence_after_common_tail _ _ hL j₀
  · simpa only [←Tshift,IdG] using convergence_after_common_tail _ _ gL j₀
  · intro t
    have AS : finSum (Aadj t)=1 := simplex_centered_adjust_sum _ _ _ _ _ (wp _) (am _)
    have BS : finSum (Badj t)=r (η t) := simplex_centered_adjust_sum _ _ _ _ _ (up _) (bm _)
    have CS : finSum (Cadj t)=h (η t) := simplex_centered_adjust_sum _ _ _ _ _ (yp _) (dm _)
    simp only [θ,γ,ζ,AwgnFieldProjection.finSum_scale,AS,BS,CS]
    unfold m q nu qY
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
  · intro t i
    obtain ⟨p,lo,hi⟩ := (cr t).2 i
    have pos := mul_pos (lp t) (Gp t)
    have L := mul_le_mul_of_nonneg_left lo (le_of_lt pos)
    have U := mul_le_mul_of_nonneg_left hi (le_of_lt pos)
    refine ⟨mul_pos pos p,?_,?_⟩ <;> rw [←Tshift] <;> dsimp only [ζ,nu,qY] <;> grind only
  · intro E t i
    rw [←Tshift]
    let YC := fun j=>simplexCenterColumns (A (τ t)) (α (τ t)) (IA (τ t)) j
    let Z := fun j=>simplexCenterColumns (B (τ t)) (β (τ t)) (IB (τ t)) j
    let ZC := fun j=>simplexCenterColumns (Y (τ t)) (δ (τ t)) (IC (τ t)) j
    let P := fun j=>w (τ t)*coordinates (A (τ t)) (α (τ t)) j +
      r (η t)*u (τ t)*coordinates (B (τ t)) (β (τ t)) j+h (η t)*y (τ t)*coordinates (Y (τ t)) (δ (τ t)) j+g (η t)*vg (τ t)*Gd (τ t) j+
      coordinates YC (gA (η t)) j+coordinates Z (gB (η t)) j+coordinates ZC (gC (η t)) j
    have H : dot (E i) P=0 := zero (η t) i
    have Eq : (fun j=>coordinates (A (τ t)) (θ t) j+ coordinates (B (τ t)) (γ t) j+coordinates (Y (τ t)) (ζ t) j+ga t*Gd (τ t) j)=
        (fun j=>(l t/w (τ t))*P j) := by
      funext j
      have HA := simplex_centered_adjust_coordinates (A (τ t)) (α (τ t)) (IA (τ t))
        (gA (η t)) (w (τ t)) 1 (wp _) j
      have HB := simplex_centered_adjust_coordinates (B (τ t)) (β (τ t)) (IB (τ t))
        (gB (η t)) (u (τ t)) (r (η t)) (up _) j
      have HC := simplex_centered_adjust_coordinates (Y (τ t)) (δ (τ t)) (IC (τ t))
        (gC (η t)) (y (τ t)) (h (η t)) (yp _) j
      have Hw := AwgnFieldToolkit.div_mul_cancel (a:=l t) (show w (τ t)≠0 by have H:=wp (τ t);grind only)
      have Hd := AwgnFieldToolkit.div_mul_cancel (a:=u (τ t)) (show w (τ t)≠0 by have H:=wp (τ t);grind only)
      change D t*w (τ t)=u (τ t) at Hd
      change w (τ t)*coordinates (A (τ t)) (Aadj t) j = _ at HA
      change u (τ t)*coordinates (B (τ t)) (Badj t) j = _ at HB
      change y (τ t)*coordinates (Y (τ t)) (Cadj t) j = _ at HC
      simp only [θ,γ,ζ,AwgnFieldProjection.coordinates_scale]
      change _ = (l t/w (τ t))*(w (τ t)*coordinates (A (τ t)) (α (τ t)) j+
        r (η t)*u (τ t)*coordinates (B (τ t)) (β (τ t)) j+h (η t)*y (τ t)*coordinates (Y (τ t)) (δ (τ t)) j+g (η t)*vg (τ t)*Gd (τ t) j+
        coordinates YC (gA (η t)) j+coordinates Z (gB (η t)) j+coordinates ZC (gC (η t)) j)
      change _ = 1*(w (τ t)*coordinates (A (τ t)) (α (τ t)) j)+coordinates YC (gA (η t)) j at HA
      change _ = r (η t)*(u (τ t)*coordinates (B (τ t)) (β (τ t)) j)+coordinates Z (gB (η t)) j at HB
      change _ = h (η t)*(y (τ t)*coordinates (Y (τ t)) (δ (τ t)) j)+coordinates ZC (gC (η t)) j at HC
      have HZ := congrArg (fun z:R=>z*(l t/w (τ t))) HC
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
      have Hgd := AwgnFieldToolkit.div_mul_cancel (a:=vg (τ t)) (show w (τ t)≠0 by have H:=wp (τ t);grind only)
      change GD t*w (τ t)=vg (τ t) at Hgd
      have Pd : (l t/w (τ t))*vg (τ t)=l t*GD t := by
        have Z0 : ((l t/w (τ t))*vg (τ t)-l t*GD t)*w (τ t)=0 := by grind only
        have J1 := congrArg (fun z:R=>z*(1/w (τ t))) Z0
        grind only
      unfold ga qD
      grind only
    rw [Eq,dot_scale_right_real,H,AwgnFieldToolkit.mul_zero]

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
