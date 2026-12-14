import GenericRootCertificate

namespace GeneralOddShell.RootPowerPilot
open N106
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

theorem gaussian_mul_assoc (a b c : Int×Int) :
    mulInt (mulInt a b) c=mulInt a (mulInt b c) := by
  rcases a with ⟨ar,ai⟩
  rcases b with ⟨br,bi⟩
  rcases c with ⟨cr,ci⟩
  apply Prod.ext <;> simp only [mulInt] <;> grind

theorem gaussian_mul_one (a : Int×Int) : mulInt a (1,0)=a := by
  rcases a with ⟨ar,ai⟩
  simp [mulInt]

theorem gaussian_power_add (a : Int×Int) (m n : Nat) :
    powInt a (m+n)=mulInt (powInt a m) (powInt a n) := by
  induction n with
  | zero => simp only [Nat.add_zero,powInt,gaussian_mul_one]
  | succ n ih =>
    rw [Nat.add_succ,powInt,powInt,ih,gaussian_mul_assoc]

def binaryPowFuel (a : Int×Int) : Nat→Nat→Int×Int
  | 0, _ => (1,0)
  | fuel+1,n =>
      if n=0 then (1,0)
      else
        let q := binaryPowFuel a fuel (n/2)
        let q2 := mulInt q q
        if n%2=0 then q2 else mulInt q2 a

theorem binaryPowFuel_eq (a : Int×Int) (fuel n : Nat) (h : n≤fuel) :
    binaryPowFuel a fuel n=powInt a n := by
  induction fuel generalizing n with
  | zero =>
      have z : n=0 := by omega
      simp [z,binaryPowFuel,powInt]
  | succ k ih =>
      by_cases z : n=0
      · simp [z,binaryPowFuel,powInt]
      · have small : n/2≤k := by omega
        simp only [binaryPowFuel,ite_eq_right z,ih _ small]
        by_cases even : n%2=0
        · rw [ite_eq_left even,←gaussian_power_add]
          have E : n/2+n/2=n := by omega
          rw [E]
        · rw [ite_eq_right even,←gaussian_power_add,←powInt]
          have E : (n/2+n/2).succ=n := by omega
          rw [E]

def binaryRawSign (K : Int) (n : Nat) (t : Int) : Int :=
  (binaryPowFuel (rawInt K t) n n).2

theorem binaryRawSign_eq (K : Int) (n : Nat) (t : Int) :
    binaryRawSign K n t=GeneralOddShell.rawSign K n t := by
  unfold binaryRawSign GeneralOddShell.rawSign
  rw [binaryPowFuel_eq _ _ _ (Nat.le_refl _)]

#print axioms binaryPowFuel_eq
#print axioms binaryRawSign_eq
end GeneralOddShell.RootPowerPilot
