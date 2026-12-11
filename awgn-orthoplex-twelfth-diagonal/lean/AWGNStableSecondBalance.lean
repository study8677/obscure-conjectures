import AWGNSecondBalanceWeights

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

theorem limit_congr_eventually_equal (x y : Nat→R) (a : R)
    (h : RealConverges x a) (e : ∃ N,∀ t,N≤t→x t=y t) : RealConverges y a := by
  intro ε ep
  obtain ⟨N,A⟩ := h ε ep
  obtain ⟨M,B⟩ := e
  refine ⟨N+M,fun t ht=>?_⟩
  have T := A t (by omega)
  rwa [B t (by omega)] at T

theorem stable_ratio_from_scaled_limits (x y w : Nat→R) (X Y : R) (Yp : 0<Y)
    (hx : RealConverges (fun t=>w t*x t) X)
    (hy : RealConverges (fun t=>w t*y t) Y)
    (wy : ∃ N,∀ t,N≤t→y t≠0) :
    RealConverges (fun t=>x t/y t) (X/Y) := by
  apply recovery_limit_when_weight_positive (fun t=>w t*y t) _ Y X Yp hy
  apply limit_congr_eventually_equal _ _ _ hx
  obtain ⟨N,H⟩ := wy
  refine ⟨N,fun t ht=>?_⟩
  have E : (x t/y t)*y t=x t := AwgnFieldToolkit.div_mul_cancel (H t ht)
  grind only

/-- Scaled test limits suffice for a positive second balance. The two
inverse group scales can tend to zero at unrelated rates. -/
theorem stable_two_reference_second_balance
    (a b h₀ h₁ h₂ g₀ g₁ g₂ w u d : Nat→R) (Dm Pm Ps : R)
    (wp : ∀ t,0<w t) (up : ∀ t,0<u t) (dp : ∀ t,0<d t)
    (mp : 0<Dm) (mn : Pm<0) (sp : 0<Ps) (mass : ∀ t,a t+b t=1)
    (dL : RealConverges (fun t=>d t*(h₀ t-h₁ t)) Dm)
    (dG : RealConverges (fun t=>d t*(g₀ t-g₁ t)) 0)
    (mh : RealConverges (fun t=>w t*(a t*h₀ t+b t*h₁ t)) 0)
    (mg : RealConverges (fun t=>w t*(a t*g₀ t+b t*g₁ t)) Pm)
    (sh : RealConverges (fun t=>u t*h₂ t) 0)
    (sg : RealConverges (fun t=>u t*g₂ t) Ps)
    (buf : ∃ N,∀ t,N≤t→1≤w t*(h₀ t-h₁ t)*a t ∧ 1≤w t*(h₀ t-h₁ t)*b t) :
    let D := fun t=>h₀ t-h₁ t
    let ℓ := fun t=>(g₀ t-g₁ t)/D t
    let H := fun t=>a t*h₀ t+b t*h₁ t
    let m := fun t=>a t*g₀ t+b t*g₁ t-ℓ t*H t
    let s := fun t=>g₂ t-ℓ t*h₂ t
    let r := fun t=>-(m t)/s t
    let x := fun t=>-(H t+r t*h₂ t)/D t
    RealConverges (fun t=>w t*r t/u t) ((-Pm)/Ps) ∧
    RealConverges (fun t=>w t*D t*x t) 0 ∧
    ∃ N,∀ t,N≤t→∃ A B C : R,(0<A ∧ 0<B ∧ 0<C) ∧ A+B+C=1 ∧
      A*h₀ t+B*h₁ t+C*h₂ t=0 ∧ A*g₀ t+B*g₁ t+C*g₂ t=0 ∧
      A*(1+r t)=a t+x t ∧ B*(1+r t)=b t-x t ∧ C*(1+r t)=r t := by
  intro D ℓ H m s r x
  obtain ⟨Nd,Hd⟩ := limit_strict_positive_eventually dL mp
  have Dp t (ht : Nd≤t) : 0<D t := by
    have B := Hd t ht
    by_cases U : 0<D t
    · exact U
    · have C := mul_nonneg (AwgnFieldToolkit.le_of_lt (dp t)) (show 0≤ -(D t) by grind only)
      change 0<d t*D t at B
      grind only
  have el : RealConverges ℓ 0 := by
    have H := stable_ratio_from_scaled_limits (fun t=>g₀ t-g₁ t) D d 0 Dm mp dG dL
      ⟨Nd,fun t ht=>show D t≠0 from by have P:=Dp t ht;grind only⟩
    have eq : (0:R)/Dm=0 := by grind only
    rwa [eq] at H
  have ml : RealConverges (fun t=>w t*m t) Pm := by
    have E := limit_mul _ _ _ _ el mh
    rw [AwgnFieldToolkit.zero_mul] at E
    have Q := limit_sub _ _ _ _ mg E
    have eq : (fun t=>w t*(a t*g₀ t+b t*g₁ t)-ℓ t*(w t*H t))=(fun t=>w t*m t) := by
      funext t;dsimp [m];grind only
    rw [eq] at Q
    grind only
  have sl : RealConverges (fun t=>u t*s t) Ps := by
    have E := limit_mul _ _ _ _ el sh
    rw [AwgnFieldToolkit.zero_mul] at E
    have Q := limit_sub _ _ _ _ sg E
    have eq : (fun t=>u t*g₂ t-ℓ t*(u t*h₂ t))=(fun t=>u t*s t) := by
      funext t;dsimp [s];grind only
    rw [eq] at Q
    grind only
  obtain ⟨Ns,Hs⟩ := limit_strict_positive_eventually sl sp
  have spp t (ht : Ns≤t) : 0<s t := by
    have B := Hs t ht
    by_cases V : 0<s t
    · exact V
    · have C := mul_nonneg (AwgnFieldToolkit.le_of_lt (up t)) (show 0≤ -(s t) by grind only)
      grind only
  have negm := limit_neg _ _ ml
  obtain ⟨Nm,Hm⟩ := limit_strict_positive_eventually negm (show 0< -Pm by grind only)
  have mp' t (ht : Nm≤t) : m t<0 := by
    have B := Hm t ht
    by_cases V : m t<0
    · exact V
    · have C := mul_nonneg (AwgnFieldToolkit.le_of_lt (wp t)) (show 0≤m t by grind only)
      grind only
  have rl : RealConverges (fun t=>w t*r t/u t) ((-Pm)/Ps) := by
    apply recovery_limit_when_weight_positive (fun t=>u t*s t) _ Ps (-Pm) sp sl
    apply limit_congr_eventually_equal _ _ _ negm
    refine ⟨Ns,fun t ht=>?_⟩
    have U : (w t*r t/u t)*u t=w t*r t := AwgnFieldToolkit.div_mul_cancel (by have J:=up t;grind only)
    have S : r t*s t= -(m t) := AwgnFieldToolkit.div_mul_cancel (by have J:=spp t ht;grind only)
    grind only
  let Z := fun t=>H t+r t*h₂ t
  have Rl : RealConverges (fun t=>w t*Z t) 0 := by
    have X := limit_mul _ _ _ _ rl sh
    rw [AwgnFieldToolkit.mul_zero] at X
    have A := limit_add _ _ _ _ mh X
    have eq : (fun t=>w t*H t+(w t*r t/u t)*(u t*h₂ t))=(fun t=>w t*Z t) := by
      funext t
      have U : (w t*r t/u t)*u t=w t*r t := AwgnFieldToolkit.div_mul_cancel (by have J:=up t;grind only)
      unfold Z
      grind only
    rw [eq,AwgnFieldToolkit.zero_add] at A
    exact A
  have xl : RealConverges (fun t=>w t*D t*x t) 0 := by
    apply limit_congr_eventually_equal _ _ _ (limit_neg _ _ Rl) ?_ <;> try grind only
    refine ⟨Nd,fun t ht=>?_⟩
    have C : x t*D t= -(Z t) := AwgnFieldToolkit.div_mul_cancel (by have J:=Dp t ht;grind only)
    grind only
  refine ⟨rl,xl,?_⟩
  obtain ⟨N,A⟩ := Rl 1 (by grind only)
  obtain ⟨Nb,B⟩ := buf
  refine ⟨N+Nb+Nd+Ns+Nm,fun t ht=>?_⟩
  have H1 : realAbs (w t*Z t)<1 := by
    have J := A t (by omega)
    unfold realAbs
    split <;> grind only
  have H2 := B t (by omega)
  rw [site_abs_mul_nonnegative _ _ (AwgnFieldToolkit.le_of_lt (wp t))] at H1
  have Ha : realAbs (Z t)<D t*a t := by
    by_cases V : realAbs (Z t)<D t*a t
    · exact V
    · have Q := mul_le_mul_of_nonneg_left (show D t*a t≤realAbs (Z t) by grind only)
        (AwgnFieldToolkit.le_of_lt (wp t))
      grind only
  have Hb : realAbs (Z t)<D t*b t := by
    by_cases V : realAbs (Z t)<D t*b t
    · exact V
    · have Q := mul_le_mul_of_nonneg_left (show D t*b t≤realAbs (Z t) by grind only)
        (AwgnFieldToolkit.le_of_lt (wp t))
      grind only
  exact two_reference_positive_second_weights _ _ _ _ _ _ _ _ (mass t) (Dp t (by omega))
    (mp' t (by omega)) (spp t (by omega)) Ha Hb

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
