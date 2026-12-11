import RationalCompletionReciprocal

namespace AwgnCompletion

local notation "R" => RatCompletion

instance : Add R := ⟨add⟩
instance : Mul R := ⟨mul⟩
instance : Neg R := ⟨neg⟩
instance : Sub R := ⟨fun a b=>add a (neg b)⟩
instance : NatCast R := ⟨fun n => ofRat (n : Rat)⟩
instance : IntCast R := ⟨fun n => ofRat (n : Rat)⟩
instance (n : Nat) : OfNat R n := ⟨ofRat (n : Rat)⟩
instance : SMul Nat R := ⟨fun n r => (n : R)*r⟩
instance : SMul Int R := ⟨fun n r => (n : R)*r⟩

def npow (x : R) : Nat → R
  | 0 => 1
  | n+1 => npow x n*x

instance : HPow R Nat R := ⟨npow⟩

theorem ofRat_add (a b : Rat) : ofRat (a+b)=ofRat a+ofRat b := rfl
theorem ofRat_mul (a b : Rat) : ofRat (a*b)=ofRat a*ofRat b := rfl
theorem ofRat_neg (a : Rat) : ofRat (-a)= -(ofRat a) := rfl

theorem zero_mul (x : R) : (0:R)*x=0 := by
  refine Quotient.inductionOn x ?_
  intro a
  exact Quotient.sound (close_of_pointwise (fun _ => by grind))

noncomputable instance : Lean.Grind.CommRing R where
  add_zero := add_zero
  add_comm := add_comm
  add_assoc := add_assoc
  mul_assoc := mul_assoc
  mul_one := mul_one
  mul_comm := mul_comm
  left_distrib := distribute
  one_mul := fun x => (mul_comm (ofRat 1) x).trans (mul_one x)
  right_distrib := by
    intro a b c
    change mul (add a b) c = add (mul a c) (mul b c)
    rw [mul_comm (add a b) c, distribute, mul_comm c a, mul_comm c b]
  zero_mul := zero_mul
  mul_zero := fun x => (mul_comm x (ofRat 0)).trans (zero_mul x)
  pow_zero := fun _ => rfl
  pow_succ := fun _ _ => rfl
  ofNat_succ := by
    intro n
    change ofRat ((n+1 : Nat) : Rat) = ofRat (n : Rat) + ofRat 1
    rw [←ofRat_add]
    congr 1 <;> simp
  neg_add_cancel := by
    intro a
    change add (neg a) a=ofRat 0
    rw [add_comm]
    exact add_inv a
  sub_eq_add_neg := fun _ _ => rfl
  neg_zsmul := by
    intro n a
    change ofRat ((-n : Int) : Rat)*a = -(ofRat (n : Rat)*a)
    rw [show ((-n : Int) : Rat)= -(n : Rat) by simp]
    rw [ofRat_neg]
    refine Quotient.inductionOn a ?_
    intro x
    exact Quotient.sound (close_of_pointwise (fun _ => by grind))
  intCast_neg := by
    intro n
    change ofRat ((-n : Int) : Rat)= -(ofRat (n : Rat))
    rw [←ofRat_neg]
    congr 1 <;> simp

theorem zero_ne_one : (0:R)≠1 := by
  intro H
  have h : (0:Rat)=1 := rat_injective 0 1 H
  have hh : (0:Rat)≠1 := by decide
  exact hh h

noncomputable instance : Inv R := ⟨inverse⟩
noncomputable instance : Div R := ⟨fun a b => a*b⁻¹⟩

theorem inv_zero : (0:R)⁻¹=0 := inverse_zero

theorem mul_inv_cancel {x : R} (h : x ≠ 0) : x*x⁻¹=1 := mul_inverse_cancel _ h

theorem inverse_nonzero {x : R} (h : x≠0) : x⁻¹≠0 := by
  intro h'
  have a := mul_inv_cancel h
  rw [h', Lean.Grind.Semiring.mul_zero] at a
  exact zero_ne_one a

theorem inv_inv (x : R) : (x⁻¹)⁻¹=x := by
  by_cases h : x=0
  · rw [h,inv_zero,inv_zero]
  have H₁ := mul_inv_cancel h
  have H₂ := mul_inv_cancel (inverse_nonzero h)
  calc
    (x⁻¹)⁻¹ = 1*(x⁻¹)⁻¹ := (Lean.Grind.Semiring.one_mul _).symm
    _ = (x*x⁻¹)*(x⁻¹)⁻¹ := by rw [H₁]
    _ = x*(x⁻¹*(x⁻¹)⁻¹) := Lean.Grind.Semiring.mul_assoc _ _ _
    _ = x := by rw [H₂,Lean.Grind.Semiring.mul_one]

noncomputable def zpow (x : R) : Int → R
  | .ofNat n => x^n
  | .negSucc n => (x^(n+1))⁻¹

noncomputable instance : HPow R Int R := ⟨zpow⟩

theorem zpow_neg (x : R) (n : Int) : x^(-n) = (x^n)⁻¹ := by
  cases n with
  | ofNat n =>
    cases n with
    | zero =>
      change (1:R)=(1:R)⁻¹
      have h : (1:R)≠0 := Ne.symm zero_ne_one
      have H := mul_inv_cancel h
      rw [Lean.Grind.Semiring.one_mul] at H
      exact H.symm
    | succ n => rfl
  | negSucc n =>
    change x^(n+1) = ((x^(n+1))⁻¹)⁻¹
    exact (inv_inv _).symm

noncomputable instance : Lean.Grind.Field R where
  div_eq_mul_inv := fun _ _ => rfl
  zero_ne_one := zero_ne_one
  inv_zero := inv_zero
  mul_inv_cancel := mul_inv_cancel
  zpow_zero := fun _ => rfl
  zpow_succ := fun _ _ => rfl
  zpow_neg := zpow_neg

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
