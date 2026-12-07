import Init.Omega
namespace OddEfficiencyArithmetic

theorem wordCap (m : Int) (hm : m≥28) (h : 153*m≥7*m*(m-1)) : False := by
  have hpos : 0 < m := by omega
  have h' : 7*(m-1)≤153 := by
    apply Int.le_of_mul_le_mul_left _ hpos
    simpa [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using h
  omega

theorem dropOne (n d : Nat) (hn : n=27) (hd : d=16) : d<n-1 := by omega

theorem efficiency : (20*3 : Nat)≤16*4 ∧ 2*24≤3*16 ∧ 28≤2*16 ∧ 36≤4*16 := by decide

theorem totalBudget : (16 : Nat)*9<152 := by decide

#print axioms wordCap
#print axioms dropOne
#print axioms efficiency
#print axioms totalBudget
end OddEfficiencyArithmetic
