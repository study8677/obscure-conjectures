import AWGNEnlargeOwnerProjection

namespace AwgnCompletion
local notation "R" => RatCompletion
open AwgnFieldToolkit (mul_pos)

def balancedPrimary (a b h₀ h₁ : R) : R := a*h₀+b*h₁

/-- Two-test elimination for a nearly balanced antipodal pair plus singleton.
The smallness test compares the required rebalancing only with each
original convex coefficient. The singleton coefficient may be arbitrarily
small relative to the others. -/
theorem two_reference_positive_second_weights
    (a b h₀ h₁ h₂ g₀ g₁ g₂ : R)
    (mass : a+b=1)
    (Dpos : 0<h₀-h₁)
    (mNeg : a*g₀+b*g₁-(g₀-g₁)/(h₀-h₁)*(a*h₀+b*h₁)<0)
    (sPos : 0<g₂-(g₀-g₁)/(h₀-h₁)*h₂) :
    let D := h₀-h₁
    let ℓ := (g₀-g₁)/D
    let H := a*h₀+b*h₁
    let m := a*g₀+b*g₁-ℓ*H
    let s := g₂-ℓ*h₂
    let u := -m/s
    let x := -(H+u*h₂)/D
    realAbs (H+u*h₂)<D*a →
    realAbs (H+u*h₂)<D*b →
    ∃ a' b' c' : R,(0<a' ∧ 0<b' ∧ 0<c') ∧ a'+b'+c'=1 ∧
      a'*h₀+b'*h₁+c'*h₂=0 ∧ a'*g₀+b'*g₁+c'*g₂=0 ∧
      a'*(1+u)=a+x ∧ b'*(1+u)=b-x ∧ c'*(1+u)=u := by
  intro D ℓ H m s u x Ha Hb
  have s0 : 0<s := sPos
  have m0 : m<0 := mNeg
  have D0 : 0<D := Dpos
  have us : u*s= -m := AwgnFieldToolkit.div_mul_cancel (by grind only)
  have pos_left (x y : R) (h : 0<y) (j : 0<x*y) : 0<x := by
    by_cases B : 0<x
    · exact B
    · have E := AwgnFieldToolkit.mul_nonneg (show 0≤ -x by grind only) (AwgnFieldToolkit.le_of_lt h)
      grind only
  have u0 : 0<u := pos_left u s s0 (by rw [us];grind only)
  have xd : x*D= -(H+u*h₂) := AwgnFieldToolkit.div_mul_cancel (by grind only)
  have ld : ℓ*D=g₀-g₁ := AwgnFieldToolkit.div_mul_cancel (by grind only)
  have ap : 0<a+x := by
    have F := (realAbs_bounds (H+u*h₂)).2.2
    by_cases P : 0<a+x
    · exact P
    · have V := AwgnFieldToolkit.mul_nonneg (show 0≤ -(a+x) by grind only) (AwgnFieldToolkit.le_of_lt D0)
      grind only
  have bp : 0<b-x := by
    have F := (realAbs_bounds (H+u*h₂)).2.1
    by_cases P : 0<b-x
    · exact P
    · have V := AwgnFieldToolkit.mul_nonneg (show 0≤ -(b-x) by grind only) (AwgnFieldToolkit.le_of_lt D0)
      grind only
  let a' := (a+x)/(1+u)
  let b' := (b-x)/(1+u)
  let c' := u/(1+u)
  have den : 0<1+u := by grind only
  have A : a'*(1+u)=a+x := AwgnFieldToolkit.div_mul_cancel (by grind only)
  have B : b'*(1+u)=b-x := AwgnFieldToolkit.div_mul_cancel (by grind only)
  have C : c'*(1+u)=u := AwgnFieldToolkit.div_mul_cancel (by grind only)
  have M : (a'+b'+c'-1)*(1+u)=0 := by grind only
  have Z := AwgnFieldToolkit.div_mul_cancel (a:=(1:R)) (b:=1+u) (by grind only)
  have mt : a'+b'+c'=1 := by
    have P := congrArg (fun x:R=>x*((1:R)/(1+u))) M
    grind only
  have H0 : (a+x)*h₀+(b-x)*h₁+u*h₂=0 := by
    change x*(h₀-h₁)= -(a*h₀+b*h₁+u*h₂) at xd
    grind only
  have G0 : (a+x)*g₀+(b-x)*g₁+u*g₂=0 := by
    have ld' : x*(g₀-g₁)=ℓ*(x*D) := by
      rw [←ld]
      grind only
    rw [xd] at ld'
    change u*(g₂-ℓ*h₂)= -(a*g₀+b*g₁-ℓ*(a*h₀+b*h₁)) at us
    unfold H at ld'
    grind only
  have cancel (y : R) (h : y*(1+u)=0) : y=0 := by
    have J := congrArg (fun x:R=>x*((1:R)/(1+u))) h
    grind only
  have HH : a'*h₀+b'*h₁+c'*h₂=0 := by
    apply cancel
    calc
      _ = (a'*(1+u))*h₀+(b'*(1+u))*h₁+(c'*(1+u))*h₂ := by grind only
      _ = 0 := by rw [A,B,C,H0]
  have GG : a'*g₀+b'*g₁+c'*g₂=0 := by
    apply cancel
    calc
      _ = (a'*(1+u))*g₀+(b'*(1+u))*g₁+(c'*(1+u))*g₂ := by grind only
      _ = 0 := by rw [A,B,C,G0]
  exact ⟨a',b',c',⟨pos_left a' _ den (by rw [A];exact ap),pos_left b' _ den (by rw [B];exact bp),pos_left c' _ den (by rw [C];exact u0)⟩,mt,HH,GG,A,B,C⟩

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
