import AWGNScaledRowProxyRelativeScoreTail

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldProjection (finSum)
open AwgnFieldToolkit (le_of_lt mul_nonneg mul_le_mul_of_nonneg_left le_trans)

set_option maxHeartbeats 1300000 in
/-- An inactive owner contributes zero receiver load, regardless of the positive
virtual row scaling it needs for the Gram and forcing estimates. -/
theorem proxy_weighted_receiver_load {n a : Nat}
    (o : Fin n→Option (Fin a)) (live : Fin a→Bool) (θ raw : Fin a→R) (v ρ : Fin n→R)
    (s K C B : R) (Ct : 0≤C) (Bt : 0≤B)
    (θ0 : ∀ i,0≤θ i) (mass : finSum (fun i=>if live i then θ i else 0)=1)
    (ρp : ∀ i,0<ρ i) (aCap : ∀ i,live i=true→raw i≤K)
    (ρAct : ∀ i j,o i=some j→live j=true→ρ i*s=θ j)
    (aBound : ∀ i j,o i=some j→live j=true→realAbs (v i)≤C*s*(K-raw j))
    (off : ∀ i j,o i=some j→live j=false→v i=0)
    (free : ∀ i,o i=none→ρ i*realAbs (v i)≤B) :
    let S := finSum (fun i=>if live i then θ i*raw i else 0)
    S≤K ∧ finSum (fun i=>ρ i*realAbs (v i))≤((n:R)*C)*(K-S)+(n:R)*B := by
  intro S
  let w := fun i=>if live i then θ i else (0:R)
  have w0 i : 0≤w i := by
    cases H:live i <;> simp only [w,H,Bool.false_eq_true,ite_false,ite_true]
    · exact AwgnFieldToolkit.le_refl
    · exact θ0 i
  have ex : S=finSum (fun i=>w i*raw i) := by
    dsimp only [S];congr 1;funext i
    cases H:live i <;> simp only [w,H,Bool.false_eq_true,ite_false,ite_true,AwgnFieldToolkit.zero_mul]
  have gap : K-S=finSum (fun j=>w j*(K-raw j)) := by
    have E : (fun j=>w j*(K-raw j))=(fun j=>K*w j-w j*raw j) := by funext j;grind only
    rw [E,AwgnFieldProjection.finSum_sub,AwgnFieldProjection.finSum_scale,ex]
    change finSum w=1 at mass
    rw [mass];grind only
  have term i : 0≤w i*(K-raw i) := by
    cases H:live i
    · simp only [w,H,Bool.false_eq_true,ite_false,AwgnFieldToolkit.zero_mul]
      exact AwgnFieldToolkit.le_refl
    · exact mul_nonneg (w0 i) (by have F:=aCap i H;grind only)
  have S0 : 0≤K-S := by rw [gap];exact AwgnFieldProjection.finSum_nonneg _ term
  refine ⟨by grind only,?_⟩
  have one i : ρ i*realAbs (v i)≤C*(K-S)+B := by
    have Q := mul_nonneg Ct S0
    cases H:o i with
    | none => have hh:=free i H;grind only
    | some j =>
      cases h:live j
      · rw [off i j H h,show realAbs (0:R)=0 by unfold realAbs;split <;> grind only,
          AwgnFieldToolkit.mul_zero]
        grind only
      · have R := ρAct i j H h
        have Q := mul_le_mul_of_nonneg_left (aBound i j H h) (le_of_lt (ρp i))
        have J := nonnegative_finSum_term_le _ term j
        rw [←gap] at J
        simp only [w,h,ite_true] at J
        calc
          _ ≤ ρ i*(C*s*(K-raw j)) := Q
          _ = C*(θ j*(K-raw j)) := by grind only
          _ ≤ C*(K-S) := mul_le_mul_of_nonneg_left J Ct
          _ ≤ _ := by grind only
  have H := AwgnFieldProjection.finSum_le _ _ one
  rw [finSum_const_real] at H
  exact le_trans H (by grind only)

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
