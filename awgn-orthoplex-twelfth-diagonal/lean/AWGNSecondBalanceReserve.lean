import AWGNStableSecondBalance
import AWGNOppositeBalancedMacroRate

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans)

theorem primary_pair_exact_weight_reserve (a b h k : R)
    (m : a+b=1) (z : a*h+b*k=0) :
    (h-k)*a= -k ∧ (h-k)*b=h := by constructor <;> grind only

/-- Stability margin for rebalancing after the first macro has already
lost a scale. The primary weights were chosen against the old tests; the
new tests are allowed to differ before taking normalized limits. -/
theorem second_balance_buffer_from_anchor_rates
    (a b h₀ h₁ H₀ H₁ w u v : Nat→R) (p q : R)
    (pp : 0<p) (qn : q<0) (m : ∀ t,a t+b t=1)
    (a0 : ∀ t,0≤a t) (b0 : ∀ t,0≤b t)
    (wp : ∀ t,0<w t) (up : ∀ t,0<u t) (vp : ∀ t,0<v t)
    (wu : RealConverges (fun t=>u t/w t) 0) (wv : RealConverges (fun t=>v t/w t) 0)
    (po : RealConverges (fun t=>u t*h₀ t) p) (pn : RealConverges (fun t=>u t*H₀ t) p)
    (qo : RealConverges (fun t=>v t*h₁ t) q) (qn' : RealConverges (fun t=>v t*H₁ t) q)
    (bal : ∃ N,∀ t,N≤t→a t*h₀ t+b t*h₁ t=0) :
    ∃ N,∀ t,N≤t→1≤w t*(H₀ t-H₁ t)*a t ∧ 1≤w t*(H₀ t-H₁ t)*b t := by
  have Pos : RealConverges (fun t=>u t*(2*H₀ t-h₀ t)) p := by
    have P := limit_mul _ _ _ _ (limit_const (2:R)) pn
    have G := limit_sub _ _ _ _ P po
    have I : (fun t=>2*(u t*H₀ t)-u t*h₀ t)=(fun t=>u t*(2*H₀ t-h₀ t)) := by funext t;grind only
    have J : 2*p-p=p := by grind only
    rwa [I,J] at G
  have Neg : RealConverges (fun t=>v t*(h₁ t-2*H₁ t)) (-q) := by
    have P := limit_mul _ _ _ _ (limit_const (2:R)) qn'
    have G := limit_sub _ _ _ _ qo P
    have I : (fun t=>v t*h₁ t-2*(v t*H₁ t))=(fun t=>v t*(h₁ t-2*H₁ t)) := by funext t;grind only
    have J : q-2*q= -q := by grind only
    rwa [I,J] at G
  obtain ⟨Np,Hp⟩ := limit_strict_positive_eventually Pos pp
  obtain ⟨Nq,Hq⟩ := limit_strict_positive_eventually Neg (show 0< -q by grind only)
  have old0 : RealConverges (fun t=>u t*h₀ t-2*(u t/w t)) p := by
    have H := limit_sub _ _ _ _ po (limit_mul _ _ _ _ (limit_const (2:R)) wu)
    have E : p-2*0=p := by grind only
    rwa [E] at H
  have old1 : RealConverges (fun t=> -(v t*h₁ t)-2*(v t/w t)) (-q) := by
    have H := limit_sub _ _ _ _ (limit_neg _ _ qo) (limit_mul _ _ _ _ (limit_const (2:R)) wv)
    have E : -q-2*0= -q := by grind only
    rwa [E] at H
  obtain ⟨N0,H0⟩ := limit_strict_positive_eventually old0 pp
  obtain ⟨N1,H1⟩ := limit_strict_positive_eventually old1 (show 0< -q by grind only)
  obtain ⟨Nb,Hb⟩ := bal
  refine ⟨Np+Nq+N0+N1+Nb,fun t ht=>?_⟩
  have D : h₀ t-h₁ t≤2*(H₀ t-H₁ t) := by
    have P := Hp t (by omega)
    have Q := Hq t (by omega)
    by_cases Rtest : h₀ t-h₁ t≤2*(H₀ t-H₁ t)
    · exact Rtest
    · by_cases V : 0<2*H₀ t-h₀ t
      · have T := mul_nonneg (AwgnFieldToolkit.le_of_lt (vp t)) (show 0≤ -(h₁ t-2*H₁ t) by grind only)
        grind only
      · have T := mul_nonneg (AwgnFieldToolkit.le_of_lt (up t)) (show 0≤ -(2*H₀ t-h₀ t) by grind only)
        grind only
  have R0 := H0 t (by omega)
  have R1 := H1 t (by omega)
  have Wu : (u t/w t)*w t=u t := AwgnFieldToolkit.div_mul_cancel (by have H:=wp t;grind only)
  have Wv : (v t/w t)*w t=v t := AwgnFieldToolkit.div_mul_cancel (by have H:=wp t;grind only)
  have ratioN (γ : R) (gp : 0<γ) (E : (γ/w t)*w t=γ) : 0≤γ/w t := by
    by_cases P : 0≤γ/w t
    · exact P
    · have Q := AwgnFieldToolkit.mul_pos (show 0< -(γ/w t) by grind only) (wp t)
      grind only
  have S0 : 2≤w t*h₀ t := by
    by_cases U : 2≤w t*h₀ t
    · exact U
    · have J := mul_le_mul_of_nonneg_left (show w t*h₀ t≤2 by grind only) (ratioN (u t) (up t) Wu)
      have eq : (u t/w t)*(w t*h₀ t)=u t*h₀ t := by
        calc
          _=((u t/w t)*w t)*h₀ t := by grind only
          _=_ := by rw [Wu]
      rw [eq] at J
      grind only
  have S1 : 2≤w t*(-h₁ t) := by
    by_cases U : 2≤w t*(-h₁ t)
    · exact U
    · have J := mul_le_mul_of_nonneg_left (show w t*(-h₁ t)≤2 by grind only) (ratioN (v t) (vp t) Wv)
      have eq : (v t/w t)*(w t*(-h₁ t))= -(v t*h₁ t) := by
        calc
          _=((v t/w t)*w t)*(-h₁ t) := by grind only
          _=_ := by rw [Wv];grind only
      rw [eq] at J
      grind only
  obtain ⟨Ea,Eb⟩ := primary_pair_exact_weight_reserve _ _ _ _ (m t) (Hb t (by omega))
  have Aa := mul_le_mul_of_nonneg_right D (mul_nonneg (AwgnFieldToolkit.le_of_lt (wp t)) (a0 t))
  have Ab := mul_le_mul_of_nonneg_right D (mul_nonneg (AwgnFieldToolkit.le_of_lt (wp t)) (b0 t))
  have Pu : w t*(h₀ t-h₁ t)*a t=w t*(-h₁ t) := by
    calc
      _=w t*((h₀ t-h₁ t)*a t) := by grind only
      _=_ := by rw [Ea]
  have Pv : w t*(h₀ t-h₁ t)*b t=w t*h₀ t := by
    calc
      _=w t*((h₀ t-h₁ t)*b t) := by grind only
      _=_ := by rw [Eb]
  exact ⟨by grind only,by grind only⟩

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
