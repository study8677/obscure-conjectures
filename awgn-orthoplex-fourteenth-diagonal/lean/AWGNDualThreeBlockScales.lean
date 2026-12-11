import AWGNDualThreeBlockScaleLimits
import AWGNThreeBlockRescaledSolve
import AWGNGeneralPhysicalOppositeTransfer

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (mul_pos le_of_lt mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right div_mul_cancel)

theorem dual_eventually_le_of_zero {x : Nat→R} {c : R}
    (L : RealConverges x 0) (cp : 0<c) : ∃ N,∀ t,N≤t→x t≤c := by
  obtain ⟨N,H⟩ := L c cp
  exact ⟨N,fun t ht=>by have P:=H t ht;grind only⟩

theorem dual_scale_const_limit (x : Nat→R) (k : R) (L : RealConverges x 0) :
    RealConverges (fun t=>k*x t) 0 := by
  simpa only [AwgnFieldToolkit.mul_zero] using limit_mul _ _ _ _ (limit_const k) L

theorem dual_scale_le_of_product {x y z : R} (p : 0<y) (H : x/y≤z) : x≤z*y := by
  have E := div_mul_cancel (a:=x) (show y≠0 by grind only)
  have T := mul_le_mul_of_nonneg_right H (le_of_lt p)
  rwa [E] at T

set_option maxHeartbeats 3000000 in
/-- Common tail for the three independently scaled blocks and their free-row
receiver error. No boundedness of the individual heavy or free scale is needed. -/
theorem dual_three_block_scales_eventual {a b : Nat}
    (s lam mu D PA PB LA LB : Nat→R) (α : Nat→Fin a→R) (β : Nat→Fin b→R)
    (H G F c : R) (Hp : 0<H) (Fp : 0<F) (cp : 0<c) (G0 : 0≤G)
    (sp : ∀ t,0<s t) (lp : ∀ t,0<lam t) (mp : ∀ t,0<mu t)
    (DL : ∃ N,∀ t,N≤t→0<D t)
    (lap : ∀ t,0<LA t) (lbp : ∀ t,0<LB t)
    (αp : ∀ t i,0<α t i) (βp : ∀ t i,0<β t i)
    (sL : RealConverges s 0)
    (al : RealConverges (fun t=>s t*s t*LA t*PA t) 0)
    (bl : RealConverges (fun t=>s t*s t*LB t*PB t) 0)
    (crossA : ∀ i,RealConverges (fun t=>(mu t/lam t)*(s t*s t*D t/(α t i*α t i))) 0)
    (crossB : ∀ i,RealConverges (fun t=>(s t*s t*D t/(β t i*β t i))/(mu t/lam t)) 0)
    (freeA : RealConverges (fun t=>s t*s t*s t*s t*PA t*(LA t+(lam t/mu t)*LB t)) 0)
    (freeB : RealConverges (fun t=>s t*s t*s t*s t*PB t*(LB t+(mu t/lam t)*LA t)) 0)
    (freeS : RealConverges (fun t=>s t*s t*s t*s t*D t*(mu t*LA t+lam t*LB t)) 0) :
    let h := fun t=>H*(s t*s t)
    let g := fun t=>G*(s t*s t)*D t
    let MA := fun t=>mu t*s t*D t
    let MB := fun t=>lam t*s t*D t
    let C := 1/c
    let MF := fun t=>C*h t*F*(MA t*LA t+MB t*LB t)
    RealConverges (fun t=>MF t*s t) 0 ∧
    ∃ N,∀ t,N≤t→
      0<MA t ∧ 0<MB t ∧ 0<MF t ∧ 0≤g t ∧
      h t*PA t*LA t≤c ∧ h t*PB t*LB t≤c ∧
      (∀ j,g t*MB t≤c*MA t*(β t j*β t j)) ∧
      (∀ i,g t*MA t≤c*MB t*(α t i*α t i)) ∧
      h t*PA t*F*MF t≤c*MA t ∧ h t*PB t*F*MF t≤c*MB t ∧
      h t*F*LA t*MA t≤c*MF t ∧ h t*F*LB t*MB t≤c*MF t ∧ h t*F*F≤c := by
  intro h g MA MB C MF
  have Cp : 0<C := inverse_positive_of_positive _ cp
  have Cc : c*C=1 := by
    have E := div_mul_cancel (a:=1) (show c≠0 by grind only)
    dsimp [C]
    grind only
  have hp t : 0<h t := mul_pos Hp (mul_pos (sp t) (sp t))
  have hlA : RealConverges (fun t=>h t*PA t*LA t) 0 := by
    have L := dual_scale_const_limit _ H al
    have E : (fun t=>H*(s t*s t*LA t*PA t))=(fun t=>h t*PA t*LA t) := by
      funext t;dsimp [h];grind only
    rwa [E] at L
  have hlB : RealConverges (fun t=>h t*PB t*LB t) 0 := by
    have L := dual_scale_const_limit _ H bl
    have E : (fun t=>H*(s t*s t*LB t*PB t))=(fun t=>h t*PB t*LB t) := by
      funext t;dsimp [h];grind only
    rwa [E] at L
  have hFF : RealConverges (fun t=>h t*F*F) 0 := by
    have l := limit_mul _ _ _ _ sL sL
    rw [AwgnFieldToolkit.zero_mul] at l
    have L := dual_scale_const_limit _ (H*F*F) l
    have E : (fun t=>(H*F*F)*(s t*s t))=(fun t=>h t*F*F) := by
      funext t;dsimp [h];grind only
    rwa [E] at L
  have FL : RealConverges (fun t=>MF t*s t) 0 := by
    have L := dual_scale_const_limit _ (C*H*F) freeS
    have E : (fun t=>(C*H*F)*(s t*s t*s t*s t*D t*(mu t*LA t+lam t*LB t)))=(fun t=>MF t*s t) := by
      funext t;dsimp [MF,MA,MB,h];grind only
    rwa [E] at L
  obtain ⟨N1,A⟩ := dual_eventually_le_of_zero hlA cp
  obtain ⟨N2,B⟩ := dual_eventually_le_of_zero hlB cp
  obtain ⟨N3,Z⟩ := DL
  obtain ⟨N4,Y⟩ := dual_eventually_le_of_zero hFF cp
  obtain ⟨N5,XA⟩ := dual_eventually_le_of_zero (dual_scale_const_limit _ (C*H*H*F*F) freeA) cp
  obtain ⟨N6,XB⟩ := dual_eventually_le_of_zero (dual_scale_const_limit _ (C*H*H*F*F) freeB) cp
  obtain ⟨N7,BA⟩ := general_finite_common_tail _ (fun i=>dual_eventually_le_of_zero (dual_scale_const_limit _ G (crossA i)) cp)
  obtain ⟨N8,AB⟩ := general_finite_common_tail _ (fun i=>dual_eventually_le_of_zero (dual_scale_const_limit _ G (crossB i)) cp)
  refine ⟨FL,N1+N2+N3+N4+N5+N6+N7+N8,fun t ht=>?_⟩
  have dd := Z t (by omega)
  have ma : 0<MA t := mul_pos (mul_pos (mp t) (sp t)) dd
  have mb : 0<MB t := mul_pos (mul_pos (lp t) (sp t)) dd
  have wA := mul_pos ma (lap t)
  have wB := mul_pos mb (lbp t)
  have mf : 0<MF t := mul_pos (mul_pos (mul_pos Cp (hp t)) Fp) (by grind only)
  have g0 : 0≤g t := mul_nonneg (mul_nonneg G0 (mul_nonneg (le_of_lt (sp t)) (le_of_lt (sp t)))) (le_of_lt dd)
  have lamb := div_mul_cancel (a:=lam t) (show mu t≠0 by have H:=mp t;grind only)
  have mulb := div_mul_cancel (a:=mu t) (show lam t≠0 by have H:=lp t;grind only)
  refine ⟨ma,mb,mf,g0,A t (by omega),B t (by omega),?_,?_,?_,?_,?_,?_,Y t (by omega)⟩
  · intro j
    have M := AB t (by omega) j
    have pp := mul_pos (βp t j) (βp t j)
    have U := div_mul_cancel (a:=s t*s t*D t) (show β t j*β t j≠0 by have J:=pp;grind only)
    have J := (dual_positive_quantities_nonzero _ _ (mp t) (lp t)).2.2.2
    have K := div_mul_cancel (a:=s t*s t*D t/(β t j*β t j)) (show mu t/lam t≠0 by grind only)
    have T := mul_le_mul_of_nonneg_right M (le_of_lt (mul_pos pp ma))
    have E : ((s t*s t*D t/(β t j*β t j))/(mu t/lam t))*mu t*(β t j*β t j)=
        lam t*(s t*s t*D t) := calc
      _ = (((s t*s t*D t/(β t j*β t j))/(mu t/lam t))*(mu t/lam t))*lam t*(β t j*β t j) := by grind only
      _ = _ := by rw [K];grind only
    dsimp [g,MA,MB] at *
    grind only
  · intro i
    have M := BA t (by omega) i
    have pp := mul_pos (αp t i) (αp t i)
    have U := div_mul_cancel (a:=s t*s t*D t) (show α t i*α t i≠0 by have J:=pp;grind only)
    have T := mul_le_mul_of_nonneg_right M (le_of_lt (mul_pos pp mb))
    dsimp [g,MA,MB] at *
    grind only
  · have M := XA t (by omega)
    have T := mul_le_mul_of_nonneg_right M (le_of_lt ma)
    dsimp [h,MF,MA,MB] at *
    grind only
  · have M := XB t (by omega)
    have T := mul_le_mul_of_nonneg_right M (le_of_lt mb)
    dsimp [h,MF,MA,MB] at *
    grind only
  · have E : c*MF t=h t*F*(MA t*LA t+MB t*LB t) := by
      dsimp only [MF]
      calc
        _=(c*C)*(h t*F*(MA t*LA t+MB t*LB t)) := by grind only
        _=_ := by rw [Cc];grind only
    rw [E]
    have T := mul_le_mul_of_nonneg_left (show MA t*LA t≤MA t*LA t+MB t*LB t by grind only)
      (mul_nonneg (le_of_lt (hp t)) (le_of_lt Fp))
    grind only
  · have E : c*MF t=h t*F*(MA t*LA t+MB t*LB t) := by
      dsimp only [MF]
      calc
        _=(c*C)*(h t*F*(MA t*LA t+MB t*LB t)) := by grind only
        _=_ := by rw [Cc];grind only
    rw [E]
    have T := mul_le_mul_of_nonneg_left (show MB t*LB t≤MA t*LA t+MB t*LB t by grind only)
      (mul_nonneg (le_of_lt (hp t)) (le_of_lt Fp))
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
