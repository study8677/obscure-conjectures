import Init.Omega
namespace SmallSideStructureArithmetic

theorem side : 2*8+2*20=56 ∧ 9-3>5 := by decide
theorem slot :
  (List.range 21).filter (fun b => b*(21-b)≤105) =
    ([0,1,2,3,4,5,6,7,8,13,14,15,16,17,18,19,20] : List Nat) := by decide
theorem graph :
  (697+3*19)/2-171=206 ∧ 15*24/4=90 ∧ 15*7+90<206 ∧
  13+14*(24-13)<2*86 ∧ 14+14*(24-14)<2*79 ∧
  5+(19+7-20)>10 := by decide
theorem deficits (b : Int) (hb : b≤31) : 2*b-54<b-21 := by omega
theorem three :
  183-43=140 ∧ 12*21/4=63 ∧ 63+12+3*31=168 ∧
  13+11*11<140 ∧ 5*12+7*11<140 := by decide

#print axioms side
#print axioms slot
#print axioms graph
#print axioms deficits
#print axioms three
end SmallSideStructureArithmetic
