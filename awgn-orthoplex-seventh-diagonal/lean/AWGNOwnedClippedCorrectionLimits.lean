import AWGNPhysicalOwnedClippedThree

namespace AwgnCompletion
local notation "R" => RatCompletion

/-- Dimensionless owner profiles control the signed projection error.
The heavy cross score need not itself converge. -/
theorem owned_clipped_correction_limits {n : Nat}
    (p s LA NB NF κ J Θ D : Nat→R) (S G H Q L c capF nF : R)
    (lp : RealConverges (fun t=>p t*s t) 0)
    (la : RealConverges (fun t=>p t*s t*s t*LA t) 0)
    (ls : RealConverges s 0)
    (ln : RealConverges (fun t=>s t*NB t) 0)
    (lf : RealConverges NF nF)
    (ld : RealConverges (fun t=>s t*D t) 0)
    (T0 : ∀ t,0≤Θ t) (T1 : ∀ t,Θ t≤1)
    (Kf : ∀ t,κ t=2*(S*s t+(G*(s t*s t)*(p t*s t))*((n:R)*LA t)))
    (Jf : ∀ t,J t=2*(H*(s t*s t))*(p t*s t)*capF*NB t) :
    let Hb := fun t=>2*(NB t*NB t)
    let A := fun t=>((1+c)*(p t*s t)*(S*s t)*((n:R)*LA t))+(n:R)*((κ t*Hb t+L*Hb t*(S*s t))*(S*s t))
    let B := fun t=>(n:R)*((κ t*L+Θ t*J t)*(S*s t)*D t)+((1+c)*Θ t*(p t*s t))*(Q*NF t)*s t*capF
    RealConverges A 0 ∧ RealConverges B 0 := by
  intro Hb A B
  let k := fun t=>2*(S+(G*(n:R))*(p t*s t*s t*LA t))
  let j := fun t=>2*H*capF*((p t*s t)*(s t*NB t))
  have kl t : κ t=s t*k t := by rw [Kf];dsimp [k];grind only
  have jl t : J t=s t*j t := by rw [Jf];dsimp [j];grind only
  have kL : RealConverges k (2*S) := by
    have P := limit_mul _ _ _ _ (limit_const (G*(n:R))) la
    rw [AwgnFieldToolkit.mul_zero] at P
    have A := limit_add _ _ _ _ (limit_const S) P
    rw [AwgnFieldToolkit.add_zero] at A
    exact limit_mul _ _ _ _ (limit_const (2:R)) A
  have jL : RealConverges j 0 := by
    have P := limit_mul _ _ _ _ lp ln
    rw [AwgnFieldToolkit.mul_zero] at P
    have A := limit_mul _ _ _ _ (limit_const (2*H*capF)) P
    rwa [AwgnFieldToolkit.mul_zero] at A
  have Lκ : RealConverges κ 0 := by
    have P := limit_mul _ _ _ _ ls kL
    simpa only [←kl,AwgnFieldToolkit.zero_mul] using P
  have LJ : RealConverges J 0 := by
    have P := limit_mul _ _ _ _ ls jL
    simpa only [←jl,AwgnFieldToolkit.mul_zero] using P
  have mult_box : ∀ (g : Nat→R),RealConverges g 0→RealConverges (fun t=>Θ t*g t) 0 := by
    intro g gl ε ep
    obtain ⟨N,H⟩ := gl ε ep
    refine ⟨N,fun t nt=>?_⟩
    have T := H t nt
    have a := AwgnFieldToolkit.mul_le_mul_of_nonneg_left
      (show g t≤realAbs (g t) from (realAbs_bounds (g t)).2.2) (T0 t)
    have b := AwgnFieldToolkit.mul_le_mul_of_nonneg_left
      (show -(realAbs (g t))≤g t from (realAbs_bounds (g t)).2.1) (T0 t)
    have c := AwgnFieldToolkit.mul_le_mul_of_nonneg_right (T1 t) (realAbs_bounds (g t)).1
    have D : realAbs (g t)<ε := by
      unfold realAbs
      split <;> grind only
    change Θ t*g t-0<ε ∧ 0-Θ t*g t<ε
    exact ⟨by grind only,by grind only⟩
  constructor
  · have a1 := limit_mul _ _ _ _ (limit_const ((1+c)*S*(n:R))) la
    have xx : RealConverges (fun t=>(s t*NB t)*(s t*NB t)) 0 := by
      have P := limit_mul _ _ _ _ ln ln
      rwa [AwgnFieldToolkit.mul_zero] at P
    have P := limit_add _ _ _ _ kL (limit_const (L*S))
    have Qm := limit_mul _ _ _ _ P xx
    rw [AwgnFieldToolkit.mul_zero] at Qm
    have a2 := limit_mul _ _ _ _ (limit_const (2*(n:R)*S)) Qm
    have Lm := limit_add _ _ _ _ a1 a2
    simp only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.zero_add] at Lm
    have e : (fun t=>((1+c)*S*(n:R))*(p t*s t*s t*LA t)+
      (2*(n:R)*S)*((k t+L*S)*((s t*NB t)*(s t*NB t))))=A := by
      funext t
      dsimp [A,Hb]
      rw [kl]
      grind only
    rwa [e] at Lm
  · have cL := limit_mul _ _ _ _ Lκ (limit_const L)
    rw [AwgnFieldToolkit.zero_mul] at cL
    have D' := limit_add _ _ _ _ cL (mult_box _ LJ)
    rw [AwgnFieldToolkit.zero_add] at D'
    have D'' := limit_mul _ _ _ _ D' ld
    rw [AwgnFieldToolkit.mul_zero] at D''
    have b1 := limit_mul _ _ _ _ (limit_const ((n:R)*S)) D''
    have z := mult_box _ lp
    have v := limit_mul _ _ _ _ z lf
    rw [AwgnFieldToolkit.zero_mul] at v
    have v' := limit_mul _ _ _ _ v ls
    rw [AwgnFieldToolkit.mul_zero] at v'
    have b2 := limit_mul _ _ _ _ (limit_const ((1+c)*Q*capF)) v'
    have Lm := limit_add _ _ _ _ b1 b2
    simp only [AwgnFieldToolkit.mul_zero,AwgnFieldToolkit.zero_add] at Lm
    have e : (fun t=>((n:R)*S)*((κ t*L+Θ t*J t)*(s t*D t))+
      ((1+c)*Q*capF)*(((Θ t*(p t*s t))*NF t)*s t))=B := by
      funext t
      dsimp [B]
      grind only
    rwa [e] at Lm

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
