import Init.Omega
namespace RankSixteenHalfArithmetic

theorem overlap : (List.range 4).all (fun r =>
    (List.range (4-r)).all (fun s => r*s≤2)) = true := by decide
theorem rectangle : 2*4=8 ∧ 3*3=9 ∧ 8+8-2=14 := by decide
theorem residual (k : Int) (h : 4≤k) : 2*k-k*(k-1)<0 := by
  have hh : 0 < k*(k-3) := Int.mul_pos (by omega) (by omega)
  rw [Int.mul_sub] at hh
  rw [Int.mul_sub]
  omega
theorem slotBounds : 80-69=11 ∧ 10-(13-5)=2 ∧ (27+1)/2-9=5 ∧ 11<6*2 := by decide
theorem cap (m δ : Int) (hm : m≤80-δ) (hd : 12≤δ) : m≤68 := by omega

#print axioms overlap
#print axioms rectangle
#print axioms residual
#print axioms slotBounds
#print axioms cap
end RankSixteenHalfArithmetic
