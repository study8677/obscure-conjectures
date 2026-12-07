import Init.Omega
namespace DenseClosingArithmetic

theorem outsideBudget :
    (8 : Nat)*18*3-17*5*3 < 2*5*18 ∧
    5*2*5>8*6 ∧ 16+2*4≤36 ∧ 230-(5*35+2*8)>36 := by decide

theorem sixModes :
    (216 : Nat)>6*34+8 ∧ 216>6*35+5 ∧ 216>5*35+2*9 ∧ 216-8>6*34 := by decide

theorem degree36 : (230 : Nat)>6*36+3 ∧ 230>7*32 := by decide

theorem pairCap :
    (List.range 41).all (fun n=>
      let v:=42+n
      7*(2*v-10)^2>11*v*(2*v-4)) = true := by decide

theorem finalRank : (33-9-3 : Nat)^2>7*6*9 := by decide

#print axioms outsideBudget
#print axioms sixModes
#print axioms degree36
#print axioms pairCap
#print axioms finalRank
end DenseClosingArithmetic
