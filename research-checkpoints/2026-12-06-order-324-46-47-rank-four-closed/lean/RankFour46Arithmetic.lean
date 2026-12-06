import Init.Omega

namespace RankFour46Arithmetic

def gramDiag (d : Int) := 9 * (d*d + (1-36-49)*d + 36*49) - 49
def middleDiag (d : Int) := -324 * (d*d + (1-9-49)*d + 9*49) + 9*49
def choose3 (n : Nat) := n * (n-1) * (n-2) / 6
def choose4 (n : Nat) := n * (n-1) * (n-2) * (n-3) / 24

theorem scale : 324 = 9 * 36 ∧ 36*49 = 49 * 36 ∧ 9*(36-9)*(49-9) = 9720 := by decide

theorem diagonals : gramDiag 46 = 95 ∧ gramDiag 47 = 176 ∧ middleDiag 47 = 9837 := by decide

theorem trace_low : 224 * 95 > 2 * 9720 := by decide

theorem determinant_floor :
    let den := 2 * (choose4 224 + 100 * choose3 224)
    (9720^3 * (224*95 - 2*9720) + den - 1) / den = 2944425 := by decide

theorem determinant_cap : 95^3 * 176 = 150898000 := by decide

theorem low_entry (p : Int) (h : -95 ≤ p) (r : (p+49) % 9 = 0) : -94 ≤ p := by omega

theorem mixed_entry (k z : Int) (hk : 0 ≤ k) ( _hz : z = 0 ∨ z = 1) :
    -121 ≤ 9*k - 72*z - 49 := by omega

theorem high_entry (k z : Int) (hk : 0 ≤ k) ( _hz : z = 0 ∨ z = 1)
    (hp : -324 * (k - 36*z) + 441 ≤ middleDiag 47) :
    -67 ≤ 9*k - 81*z - 49 := by
  have hd : middleDiag 47 = 9837 := by decide
  rw [hd] at hp
  omega

#print axioms gramDiag
#print axioms middleDiag
#print axioms choose3
#print axioms choose4
#print axioms scale
#print axioms diagonals
#print axioms trace_low
#print axioms determinant_floor
#print axioms determinant_cap
#print axioms low_entry
#print axioms mixed_entry
#print axioms high_entry
end RankFour46Arithmetic
