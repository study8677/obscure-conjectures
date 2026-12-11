import AWGNScaledRowBalancedReceiver

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_pos mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right le_trans div_mul_cancel)

theorem scaled_entry_same_owner_group
    (s la ai aj ti tj Ni Nj L P E H : R)
    (sp : 0<s) (lp : 0<la) (aip : 0<ai) (ajp : 0<aj) (tip : 0<ti) (tjp : 0<tj)
    (N0 : 0≤Ni) (N1 : 0≤Nj) (H0 : 0≤H) (L0 : 0≤L)
    (low : la*ai≤2*ti) (high : tj≤2*(la*aj))
    (NiL : Ni≤L*ai) (NP : aj*Nj≤P)
    (est : realAbs E≤H*(s*s)*Ni*Nj) :
    realAbs E*(tj/s)/(ti/s)≤4*H*(s*s)*L*P := by
  have den i (ip : 0<i) : 0<i/s := (dual_positive_quantities_nonzero _ _ ip sp).2.2.2
  have tiS : (ti/s)*s=ti := div_mul_cancel (by grind only)
  have tjS : (tj/s)*s=tj := div_mul_cancel (by grind only)
  have laa := mul_pos lp aip
  have tS := den ti tip
  have hS := mul_nonneg H0 (le_of_lt (mul_pos sp sp))
  have D := div_mul_cancel (a:=realAbs E*(tj/s)) (show ti/s≠0 by grind only)
  have E0 := (realAbs_bounds E).1
  have A := mul_le_mul_of_nonneg_right est (le_of_lt tjp)
  have B := mul_le_mul_of_nonneg_left high (mul_nonneg (mul_nonneg hS N0) N1)
  have C := mul_le_mul_of_nonneg_left NiL
    (mul_nonneg (mul_nonneg hS (le_of_lt (mul_pos (show (0:R)<2 by grind only) lp)))
      (mul_nonneg (le_of_lt ajp) N1))
  have F := mul_le_mul_of_nonneg_left NP
    (mul_nonneg (mul_nonneg (mul_nonneg hS L0) (le_of_lt laa)) (show (0:R)≤2 by grind only))
  have P0 : 0≤P := le_trans (mul_nonneg (le_of_lt ajp) N1) NP
  have G := mul_le_mul_of_nonneg_left low (mul_nonneg (mul_nonneg hS L0) (mul_nonneg (show (0:R)≤2 by grind only) P0))
  have first : realAbs E*tj≤(4*H*(s*s)*L*P)*ti := by
    calc
      _≤H*(s*s)*Ni*Nj*tj := A
      _≤H*(s*s)*Ni*Nj*(2*(la*aj)) := B
      _≤H*(s*s)*(L*ai)*Nj*(2*(la*aj)) := by grind only
      _≤(2*H*(s*s)*L*P)*(la*ai) := by grind only
      _≤_ := by grind only
  apply positive_scale_le_cancel tip
  have eq : (realAbs E*(tj/s)/(ti/s))*ti=realAbs E*tj := by
    rw [←tiS]
    have E := congrArg (fun x:R=>x*s) D
    grind only
  grind only

theorem scaled_entry_distinct_owner_groups
    (s la μ ai aj ti tj w u K E δ : R)
    (sp : 0<s) (lp : 0<la) (mp : 0<μ) (aip : 0<ai)
    (tip : 0<ti) (wp : 0<w) (up : 0<u)
    (K0 : 0≤K) (dist : 0≤δ)
    (low : la*ai≤2*ti) (high : tj≤2*(μ*aj))
    (est : realAbs E*(ai*aj)≤K*(s*s)*δ) :
    realAbs E*(tj/s)/(ti/s)≤4*K*(w*u*δ)*(w*(μ/la)/u)*(s/(w*ai))*(s/(w*ai)) := by
  have tiS : (ti/s)*s=ti := div_mul_cancel (by grind only)
  have tjS : (tj/s)*s=tj := div_mul_cancel (by grind only)
  have tipS := (dual_positive_quantities_nonzero _ _ tip sp).2.2.2
  have D := div_mul_cancel (a:=realAbs E*(tj/s)) (show ti/s≠0 by grind only)
  have wAi : 0<w*ai := mul_pos wp aip
  have WA := div_mul_cancel (a:=s) (show w*ai≠0 by grind only)
  have L := div_mul_cancel (a:=μ) (show la≠0 by grind only)
  have U := div_mul_cancel (a:=w*(μ/la)) (show u≠0 by grind only)
  have E0 := (realAbs_bounds E).1
  have C := mul_le_mul_of_nonneg_left high (mul_nonneg E0 (le_of_lt aip))
  have D1 := mul_le_mul_of_nonneg_right est (le_of_lt (mul_pos (show (0:R)<2 by grind only) mp))
  have bound : realAbs E*tj*ai≤2*μ*K*(s*s)*δ := by
    calc
      _≤realAbs E*(ai*aj)*(2*μ) := by grind only
      _≤_ := by grind only
  let B := 4*K*(w*u*δ)*(w*(μ/la)/u)*(s/(w*ai))*(s/(w*ai))
  have B0 : 0≤B := by
    have rat := (dual_positive_quantities_nonzero _ _ (mul_pos wp
      (dual_positive_quantities_nonzero _ _ mp lp).2.2.2) up).2.2.2
    have S := (dual_positive_quantities_nonzero _ _ sp wAi).2.2.2
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (show (0:R)≤4 by grind only) K0) (mul_nonneg (le_of_lt (mul_pos wp up)) dist))
      (le_of_lt rat)) (le_of_lt S)) (le_of_lt S)
  have EQ : B*(la*(ai*ai))=4*μ*K*(s*s)*δ := by
    dsimp [B]
    calc
      _=4*K*((w*u*δ)*(w*(μ/la)/u))*(la*((s/(w*ai))*ai)*((s/(w*ai))*ai)) := by grind only
      _=4*K*(w*δ*(w*(μ/la)/u*u))*(la*((s/(w*ai))*ai)*((s/(w*ai))*ai)) := by grind only
      _=4*μ*K*(s*s)*δ := by rw [U];grind only
  have H := mul_le_mul_of_nonneg_left low (mul_nonneg B0 (le_of_lt aip))
  have J : 2*(realAbs E*tj*ai)≤B*(2*ti*ai) := by
    have P := mul_le_mul_of_nonneg_left bound (show (0:R)≤2 by grind only)
    calc
      _≤B*(la*(ai*ai)) := by rw [EQ];grind only
      _≤_ := by grind only
  apply positive_scale_le_cancel (mul_pos (show (0:R)<2 by grind only) (mul_pos tip aip))
  have eq : (realAbs E*(tj/s)/(ti/s))*ti=realAbs E*tj := by
    rw [←tiS]
    have X := congrArg (fun x:R=>x*s) D
    grind only
  change (2*(ti*ai))*(realAbs E*(tj/s)/(ti/s))≤(2*(ti*ai))*B
  grind only

/-- Any nonnegative term bounded by a null scale converges to zero. -/
theorem scaled_bound_limit_zero (f g : Nat→R) (L : RealConverges g 0)
    (f0 : ∀ t,0≤f t) (lefg : ∀ t,f t≤g t) : RealConverges f 0 := by
  intro ε ep
  obtain ⟨N,H⟩ := L ε ep
  refine ⟨N,fun t ht=>?_⟩
  have e := (H t ht).1
  have j := f0 t
  have k := lefg t
  exact ⟨by grind only,by grind only⟩

theorem scaled_entry_home_to_free_bound
    (s la ai ti Ni Nj L w H E : R)
    (sp : 0<s) (tip : 0<ti) (wp : 0<w) (lp : 0<la)
    (L0 : 0≤L) (Nj0 : 0≤Nj) (H0 : 0≤H)
    (low : la*ai≤2*ti) (ni : Ni≤L*ai) (est : realAbs E≤H*(s*s)*Ni*Nj) :
    realAbs E/(ti/s)≤2*H*Nj*(s*s*L)*(s/w)*(w/la) := by
  have ts : (ti/s)*s=ti := div_mul_cancel (by grind only)
  have tp : 0<ti/s := (dual_positive_quantities_nonzero _ _ tip sp).2.2.2
  have D := div_mul_cancel (a:=realAbs E) (show ti/s≠0 by grind only)
  have Hs := mul_nonneg H0 (le_of_lt (mul_pos sp sp))
  have A := mul_le_mul_of_nonneg_right ni (mul_nonneg Hs Nj0)
  have B : realAbs E≤H*Nj*(s*s)*L*ai := by grind only
  have Y := mul_nonneg H0 (mul_nonneg Nj0 (mul_nonneg (le_of_lt (mul_pos (mul_pos sp sp) sp)) L0))
  have C := mul_le_mul_of_nonneg_left low Y
  have K := mul_le_mul_of_nonneg_right B (le_of_lt (mul_pos sp lp))
  let P := 2*H*Nj*(s*s*L)*(s/w)*(w/la)
  have sw := div_mul_cancel (a:=s) (show w≠0 by grind only)
  have wl := div_mul_cancel (a:=w) (show la≠0 by grind only)
  have pEq : la*P=2*H*Nj*(s*s*L)*s := by
    dsimp [P]
    calc
      _=2*H*Nj*(s*s*L)*((s/w)*((w/la)*la)) := by grind only
      _=_ := by rw [wl,sw]
  apply positive_scale_le_cancel (mul_pos lp tip)
  change (la*ti)*(realAbs E/(ti/s))≤(la*ti)*P
  calc
    _=realAbs E*(s*la) := by have T:=congrArg (fun x:R=>x*s) D;grind only
    _≤H*Nj*(s*s)*L*ai*(s*la) := K
    _≤(2*H*Nj*(s*s*L)*s)*ti := by grind only
    _=_ := by grind only

theorem scaled_entry_free_to_home_bound
    (s ti Nj Ni H E : R)
    (sp : 0<s) (ti0 : 0≤ti) (ti1 : ti≤1) (Ni0 : 0≤Ni) (Nj0 : 0≤Nj) (H0 : 0≤H)
    (est : realAbs E≤H*(s*s)*Ni*Nj) :
    realAbs E*(ti/s)≤H*Ni*(s*Nj) := by
  have ts : (ti/s)*s=ti := div_mul_cancel (by grind only)
  have t0 : 0≤ti/s := by
    have H := mul_nonneg ti0 (le_of_lt (inverse_positive_of_positive _ sp))
    grind only
  have B := mul_le_mul_of_nonneg_right est t0
  have C := mul_le_mul_of_nonneg_left ti1 (mul_nonneg H0 (mul_nonneg Ni0 (mul_nonneg (le_of_lt sp) Nj0)))
  calc
    _≤(H*(s*s)*Ni*Nj)*(ti/s) := B
    _=(H*Ni*(s*Nj))*ti := by grind only
    _≤_ := by grind only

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
