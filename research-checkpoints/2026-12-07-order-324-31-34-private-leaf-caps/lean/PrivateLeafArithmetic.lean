import Init.Omega
namespace PrivateLeafArithmetic

theorem evenSideSmall :
  (List.range 9).all (fun i =>
    24-i/2>0 && 26-i/2≥22 && (if i<7 then 22-i/2≥19 else true)) = true := by decide

theorem bounds :
  19*6>7*16 ∧ 22*8>172 ∧ 25*24/2+9*5+9*8/2=381 ∧
    (697+3*25)/2=386 ∧ 2*(9:Nat)=18 := by decide

#print axioms evenSideSmall
#print axioms bounds
end PrivateLeafArithmetic
