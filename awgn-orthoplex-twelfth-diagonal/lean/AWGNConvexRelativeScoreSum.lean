import AWGNCompanionMovingRayClosure

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)

theorem relative_score_tail_convex_sum
    {K : R} {U V P Q l m : Nat→R}
    (u : RelativeScoreTail U P K) (v : RelativeScoreTail V Q K)
    (l0 : ∀ t,0≤l t) (m0 : ∀ t,0≤m t) (one : ∀ t,l t+m t=1) :
    RelativeScoreTail (fun t=>l t*U t+m t*V t) (fun t=>l t*P t+m t*Q t) K := by
  obtain ⟨Uc,a,b,a0,b0,aL,bL,eu⟩ := u
  obtain ⟨Vc,c,d,c0,d0,cL,dL,ev⟩ := v
  have ac := limit_add _ _ _ _ aL cL
  have bd := limit_add _ _ _ _ bL dL
  rw [AwgnFieldToolkit.zero_add] at ac bd
  have lG t := mul_nonneg (l0 t) (show 0≤K-U t by have H:=Uc t;grind only)
  have mG t := mul_nonneg (m0 t) (show 0≤K-V t by have H:=Vc t;grind only)
  refine ⟨fun t=>?_,fun t=>a t+c t,fun t=>b t+d t,fun t=>?_,fun t=>?_,ac,bd,fun t=>?_⟩
  · have A := mul_le_mul_of_nonneg_left (Uc t) (l0 t)
    have B := mul_le_mul_of_nonneg_left (Vc t) (m0 t)
    have Z : l t*K+m t*K=K := by have H:=one t;grind only
    grind only
  · have h:=a0 t;have j:=c0 t;grind only
  · have h:=b0 t;have j:=d0 t;grind only
  · let D := K-(l t*U t+m t*V t)
    have h : D=l t*(K-U t)+m t*(K-V t) := by dsimp [D];have H:=one t;grind only
    have A := mul_le_mul_of_nonneg_left (eu t) (l0 t)
    have B := mul_le_mul_of_nonneg_left (ev t) (m0 t)
    have C := mul_le_mul_of_nonneg_left (show l t*(K-U t)≤D by have Z:=mG t;grind only) (a0 t)
    have E := mul_le_mul_of_nonneg_left (show m t*(K-V t)≤D by have Z:=lG t;grind only) (c0 t)
    have f := mul_le_mul_of_nonneg_right (show l t≤1 by have H:=one t;have N:=m0 t;grind only) (b0 t)
    have g := mul_le_mul_of_nonneg_right (show m t≤1 by have H:=one t;have N:=l0 t;grind only) (d0 t)
    have aB := realAbs_bounds (U t-P t)
    have bB := realAbs_bounds (V t-Q t)
    have ap := mul_le_mul_of_nonneg_left aB.2.2 (l0 t)
    have an := mul_le_mul_of_nonneg_left aB.2.1 (l0 t)
    have bp := mul_le_mul_of_nonneg_left bB.2.2 (m0 t)
    have bn := mul_le_mul_of_nonneg_left bB.2.1 (m0 t)
    change realAbs _≤(a t+c t)*D+(b t+d t)
    unfold realAbs
    split <;> grind only

theorem relative_score_tail_add_same_deficit {K : R} {U P Q : Nat→R}
    (E : RelativeScoreTail U P K) (a b : Nat→R)
    (a0 : ∀ t,0≤a t) (b0 : ∀ t,0≤b t) (aL : RealConverges a 0) (bL : RealConverges b 0)
    (err : ∀ t,realAbs (P t-Q t)≤a t*(K-U t)+b t) :
    RelativeScoreTail U Q K := by
  obtain ⟨cap,c,d,c0,d0,cL,dL,h⟩ := E
  have ac := limit_add _ _ _ _ aL cL
  have bd := limit_add _ _ _ _ bL dL
  rw [AwgnFieldToolkit.zero_add] at ac bd
  refine ⟨cap,fun t=>a t+c t,fun t=>b t+d t,
    fun t=>by have J:=a0 t;have G:=c0 t;grind only,
    fun t=>by have J:=b0 t;have G:=d0 t;grind only,ac,bd,fun t=>?_⟩
  have H := h t
  have J := err t
  have A := realAbs_bounds (U t-P t)
  have B := realAbs_bounds (P t-Q t)
  unfold realAbs
  split <;> grind only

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
