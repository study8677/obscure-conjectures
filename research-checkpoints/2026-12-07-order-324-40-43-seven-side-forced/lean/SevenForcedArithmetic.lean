import Init.Omega
namespace SevenForcedArithmetic

theorem degreeCap : (6 : Nat)*36<9*36-94 := by decide

theorem modeCap (t p j : Nat) (ht : t≤6) (hj : j<p) (hp : p≤t) :
    35*j+9*(t-j)≤35*p+8*(t-p) := by omega

theorem rankCap (r₁ r₂ r₃ : Nat) (h₁ : r₁≥34) (h₂ : r₂≥34) (h₃ : r₃≥34) :
    r₁+r₂+r₃>81 := by omega

#print axioms degreeCap
#print axioms modeCap
#print axioms rankCap
end SevenForcedArithmetic
