import AWGNDualOwnRowsAssemblyRelative
import AWGNDualPairThreeReferenceBalance
import AWGNNormalizedPhysicalPairPacket

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (dot dot_comm coordinates finSum CoordinateIndependent)
open AwgnFieldToolkit (mul_pos le_of_lt div_mul_cancel)

set_option maxHeartbeats 2250000 in
theorem dual_pair_exact_fixed_probe_balance_with_full_rate {n d : Nat}
    (W : Nat→Fin n→Fin d→R) (hW : ∀ t,CoordinateIndependent (W t))
    (A B : Nat→Fin 2→Fin d→R) (s : Nat→R) (α β : Nat→Fin 2→R)
    (w u : Nat→R) (wp : ∀ t,0<w t) (up : ∀ t,0<u t)
    (e f x : Fin d→R) (a b : R)
    (ep : 0<dot e e) (fp : 0<dot f f) (xp : 0<dot x x) (ab : a*b<0)
    (ef : dot e f=0) (ex : dot e x=0) (fx : dot f x=0)
    (PA : normalizedPhysicalPairPacket W hW A s α w e (fun j=>a*x j))
    (PB : normalizedPhysicalPairPacket W hW B s β u f (fun j=>b*x j)) :
    ∃ J : Nat, ∃ θ γ : Nat→Fin 2→R, ∃ r : Nat→R,
      (∀ t,0<r t) ∧ RealConverges (fun t=>w (t+J)*r t/u (t+J)) (-(a/b)) ∧
      (∀ t,finSum (θ t)=finSum (α (t+J))) ∧
      (∀ t,finSum (γ t)=r t*finSum (β (t+J))) ∧
      (∀ t i,α (t+J) i/2≤θ t i ∧ θ t i≤2*α (t+J) i) ∧
      (∀ t i,r t*β (t+J) i/2≤γ t i ∧ γ t i≤2*(r t*β (t+J) i)) ∧
      let ref : Fin 3→Fin d→R := Fin.cases e (Fin.cases f (fun _ : Fin 1=>x))
      let Y := fun t=>orthogonalResidual (W (t+J)) (hW (t+J))
        (fun j=>coordinates (A (t+J)) (θ t) j+coordinates (B (t+J)) (γ t) j)
      (∀ t j,dot (ref j) (Y t)=0) ∧
      ∀ j,RealConverges (fun t=>w (t+J)*Y t j) 0 := by
  obtain ⟨apos,aL,_,_,p,_,pL,pB⟩ := PA
  obtain ⟨bpos,bL,_,_,q,_,qL,qB⟩ := PB
  let ref : Fin 3→Fin d→R := Fin.cases e (Fin.cases f (fun _ : Fin 1=>x))
  let T := fun v (j : Fin 3)=>dot (ref j) v
  let AP := fun t i=>orthogonalResidual (W t) (hW t) (A t i)
  let BP := fun t i=>orthogonalResidual (W t) (hW t) (B t i)
  let UA := fun t i=>T (AP t i)
  let UB := fun t i=>T (BP t i)
  let ee := fun j=>e j/dot e e
  let ff := fun j=>f j/dot f f
  let xx := fun j=>b*x j
  let yy := fun j=>a*x j
  have add (z h : Fin d→R) j : T (fun l=>z l+h l) j=T z j+T h j := by
    dsimp [T];rw [dot_comm,dot_add_left_real,dot_comm z,dot_comm h]
  have scl (c : R) (z : Fin d→R) j : T (fun l=>c*z l) j=c*T z j := by
    dsimp [T];rw [dot_scale_right_real]
  have minus (z h : Fin d→R) j : T (fun l=>z l-h l) j=T z j-T h j := by
    have E : (fun l=>z l-h l)=(fun l=>z l+(-1:R)*h l) := by funext l;grind only
    rw [E,add,scl];grind only
  have L {Z : Nat→Fin d→R} {v : Fin d→R} (l : ∀ j,RealConverges (fun t=>Z t j) (v j)) j :
      RealConverges (fun t=>T (Z t) j) (T v j) := limit_dot _ _ _ _ (fun _=>limit_const _) l
  have pl j : RealConverges (fun t=>p t*(UA t 0 j-UA t 1 j)) (T ee j) := by
    simpa only [scl,minus,UA] using L pL j
  have ql j : RealConverges (fun t=>q t*(UB t 0 j-UB t 1 j)) (T ff j) := by
    simpa only [scl,minus,UB] using L qL j
  have pairSum (Z : Fin 2→Fin d→R) (η : Fin 2→R) j :
      T (coordinates Z η) j=η 0*T (Z 0) j+η 1*T (Z 1) j := by
    have E : coordinates Z η=(fun l=>η 0*Z 0 l+η 1*Z 1 l) := by
      funext l
      unfold coordinates
      rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,
          AwgnFieldToolkit.add_zero]
      rfl
    rw [E,add,scl,scl]
  have al j : RealConverges (fun t=>w t*(α t 0*UA t 0 j+α t 1*UA t 1 j)) (T yy j) := by
    simpa only [scl,pairSum,UA,yy] using L aL j
  have bl j : RealConverges (fun t=>u t*(β t 0*UB t 0 j+β t 1*UB t 1 j)) (T xx j) := by
    simpa only [scl,pairSum,UB,xx] using L bL j
  have bn : b≠0 := by intro h;rw [h,AwgnFieldToolkit.mul_zero] at ab;grind only
  have cpos : 0< -(a/b) := by
    have H := mul_pos (show 0< -(a*b) by grind only)
      (inverse_positive_of_positive _ (show 0<b*b by
        by_cases P : 0<b
        · exact mul_pos P P
        · have H := mul_pos (show 0< -b by grind only) (show 0< -b by grind only)
          grind only))
    have J := div_mul_cancel (a:=1) bn
    grind only
  have side j : T yy j= -((-(a/b))*T xx j) := by
    dsimp only [yy,xx]
    rw [scl,scl]
    have E := div_mul_cancel (a:=a) bn
    grind only
  let R3 : Fin 3→Fin 3→R := Fin.cases (T ee) (Fin.cases (T ff) (fun _ : Fin 1=>T xx))
  have eq0 : T ee 0=1 := by
    have E : ee=(fun j=>(1/dot e e)*e j) := by funext j;dsimp [ee];grind only
    rw [E,scl]
    exact div_mul_cancel (a:=1) (show dot e e≠0 by grind only)
  have eq1 : T ff 1=1 := by
    have E : ff=(fun j=>(1/dot f f)*f j) := by funext j;dsimp [ff];grind only
    rw [E,scl]
    exact div_mul_cancel (a:=1) (show dot f f≠0 by grind only)
  have ef' : dot f e=0 := (dot_comm _ _).trans ef
  have ex' : dot x e=0 := (dot_comm _ _).trans ex
  have fx' : dot x f=0 := (dot_comm _ _).trans fx
  have Eee : ee=(fun j=>(1/dot e e)*e j) := by funext j;dsimp [ee];grind only
  have Eff : ff=(fun j=>(1/dot f f)*f j) := by funext j;dsimp [ff];grind only
  have e01 : T ee 1=0 := by rw [Eee,scl];change (1/dot e e)*dot f e=0;rw [ef',AwgnFieldToolkit.mul_zero]
  have e02 : T ee 2=0 := by rw [Eee,scl];change (1/dot e e)*dot x e=0;rw [ex',AwgnFieldToolkit.mul_zero]
  have e10 : T ff 0=0 := by rw [Eff,scl];change (1/dot f f)*dot e f=0;rw [ef,AwgnFieldToolkit.mul_zero]
  have e12 : T ff 2=0 := by rw [Eff,scl];change (1/dot f f)*dot x f=0;rw [fx',AwgnFieldToolkit.mul_zero]
  have e20 : T xx 0=0 := by unfold xx;rw [scl];change b*dot e x=0;rw [ex,AwgnFieldToolkit.mul_zero]
  have e21 : T xx 1=0 := by unfold xx;rw [scl];change b*dot f x=0;rw [fx,AwgnFieldToolkit.mul_zero]
  have e22 : T xx 2=b*dot x x := by unfold xx;rw [scl];rfl
  have hi : CoordinateIndependent R3 := by
    intro c E i
    have h (j : Fin 3) := E j
    have z0 := h 0; have z1 := h 1; have z2 := h 2
    change c 0*T ee 0+(c 1*T ff 0+(c 2*T xx 0+0))=0 at z0
    change c 0*T ee 1+(c 1*T ff 1+(c 2*T xx 1+0))=0 at z1
    change c 0*T ee 2+(c 1*T ff 2+(c 2*T xx 2+0))=0 at z2
    rw [eq0,e10,e20] at z0
    rw [e01,eq1,e21] at z1
    rw [e02,e12,e22] at z2
    have c0 : c 0=0 := by grind only
    have c1 : c 1=0 := by grind only
    have c2 : c 2=0 := by
      have B := div_mul_cancel (a:=1) bn
      have X := div_mul_cancel (a:=1) (show dot x x≠0 by grind only)
      have H := congrArg (fun v:R=>(1/b)*(1/dot x x)*v) z2
      grind only
    refine Fin.cases c0 (fun j=>Fin.cases c1 (fun j=>?_) j) i
    have J : j.succ.succ=(2:Fin 3) := Fin.ext (by have H:=j.isLt;change j.val+1+1=2;omega)
    rwa [J]
  obtain ⟨J,da,db,r,daL,dbL,rl,rp,aa,bb,zero⟩ := dual_pair_three_reference_balance
    UA UB α β w u p q (T ee) (T ff) (T yy) (T xx) (-(a/b))
    apos bpos wp up pl ql al bl pB qB hi cpos side
  let θ : Nat→Fin 2→R := fun t=>Fin.cases (α (t+J) 0+da t*p (t+J)/w (t+J))
    (fun _ : Fin 1=>α (t+J) 1-da t*p (t+J)/w (t+J))
  let γ : Nat→Fin 2→R := fun t=>Fin.cases (r t*β (t+J) 0+db t*q (t+J)/w (t+J))
    (fun _ : Fin 1=>r t*β (t+J) 1-db t*q (t+J)/w (t+J))
  refine ⟨J,θ,γ,r,rp,rl,?_,?_,aa,bb,?_⟩
  · intro t
    simp only [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    unfold θ
    change α (t+J) 0+da t*p (t+J)/w (t+J)+(α (t+J) 1-da t*p (t+J)/w (t+J))=_
    grind only
  · intro t
    simp only [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
    unfold γ
    change r t*β (t+J) 0+db t*q (t+J)/w (t+J)+(r t*β (t+J) 1-db t*q (t+J)/w (t+J))=_
    grind only
  · intro ref' Y
    constructor
    · intro t j
      change T (Y t) j=0
      dsimp only [Y]
      rw [orthogonal_residual_add_vectors,weighted_projection_residual_commute,weighted_projection_residual_commute,
        add,pairSum,pairSum]
      have H := zero t j
      change θ t 0*UA (t+J) 0 j+θ t 1*UA (t+J) 1 j+
        γ t 0*UB (t+J) 0 j+γ t 1*UB (t+J) 1 j=0 at H
      dsimp only [UA,UB,AP,BP] at H
      grind only
    · intro j
      let L (g : Nat→R) (a : R) (h : RealConverges g a) := convergence_after_common_tail g a h J
      have Ia := L _ _ (aL j)
      have Ib := limit_mul _ _ _ _ rl (L _ _ (bL j))
      have Ic := limit_mul _ _ _ _ daL (L _ _ (pL j))
      have Id := limit_mul _ _ _ _ dbL (L _ _ (qL j))
      have lim := limit_add _ _ _ _ (limit_add _ _ _ _ (limit_add _ _ _ _ Ia Ib) Ic) Id
      have out : a*x j+ (-(a/b))*(b*x j)+0*(e j/dot e e)+0*(f j/dot f f)=0 := by
        have L := div_mul_cancel (a:=a) bn
        grind only
      rw [out] at lim
      have pair (X : Fin 2→Fin d→R) (v : Fin 2→R) k :
          coordinates X v k=v 0*X 0 k+v 1*X 1 k := by
        unfold coordinates
        rw [AwgnFieldProjection.finSum_succ,AwgnFieldProjection.finSum_succ,
          AwgnFieldProjection.finSum_zero_size,AwgnFieldToolkit.add_zero]
        rfl
      have E : (fun t=>w (t+J)*Y t j)=
        (fun t=>w (t+J)*coordinates (AP (t+J)) (α (t+J)) j+
          (w (t+J)*r t/u (t+J))*(u (t+J)*coordinates (BP (t+J)) (β (t+J)) j)+
          da t*(p (t+J)*(AP (t+J) 0 j-AP (t+J) 1 j))+
          db t*(q (t+J)*(BP (t+J) 0 j-BP (t+J) 1 j))) := by
        funext t
        unfold Y
        rw [orthogonal_residual_add_vectors,weighted_projection_residual_commute,weighted_projection_residual_commute]
        change w (t+J)*(coordinates (AP (t+J)) (θ t) j+coordinates (BP (t+J)) (γ t) j)=_
        let T := t+J
        let ww := w T
        let uu := u T
        let aa := da t*p T
        let bb := db t*q T
        let αA := coordinates (AP T) (α T) j
        let βB := coordinates (BP T) (β T) j
        let AA := AP T 0 j-AP T 1 j
        let BB := BP T 0 j-BP T 1 j
        have Ka : coordinates (AP T) (θ t) j=αA+(aa/ww)*AA := by
          dsimp only [αA,AA]
          rw [pair,pair]
          change (α T 0+aa/ww)*AP T 0 j+(α T 1-aa/ww)*AP T 1 j=_
          grind only
        have Kb : coordinates (BP T) (γ t) j=r t*βB+(bb/ww)*BB := by
          dsimp only [βB,BB]
          rw [pair,pair]
          change (r t*β T 0+bb/ww)*BP T 0 j+(r t*β T 1-bb/ww)*BP T 1 j=_
          grind only
        have A := div_mul_cancel (a:=aa) (show ww≠0 by have h:=wp T;change 0<ww at h;grind only)
        have B := div_mul_cancel (a:=bb) (show ww≠0 by have h:=wp T;change 0<ww at h;grind only)
        have C := div_mul_cancel (a:=ww*r t) (show uu≠0 by have h:=up T;change 0<uu at h;grind only)
        change ww*(coordinates (AP T) (θ t) j+coordinates (BP T) (γ t) j)=
          ww*αA+(ww*r t/uu)*(uu*βB)+da t*(p T*AA)+db t*(q T*BB)
        rw [Ka,Kb]
        calc
          _ = ww*αA+((ww*r t)*βB)+((aa/ww)*ww)*AA+((bb/ww)*ww)*BB := by grind only
          _ = _ := by
            rw [A,B]
            have CR : (ww*r t/uu)*(uu*βB)=(ww*r t)*βB := by
              calc
                _ = ((ww*r t/uu)*uu)*βB := by grind only
                _ = _ := by rw [C]
            rw [CR]
            dsimp only [aa,bb]
            grind only
      rw [E]
      exact lim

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
