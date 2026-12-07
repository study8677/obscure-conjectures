import Init.Omega
namespace DoubleNineArithmetic

theorem degree : 154-81=73 ∧ 9*4+7*5<73 := by decide
theorem norms :
  (List.range 10).all (fun i => let q:=i+4; 54<18*q-q*q)=true := by decide
theorem budget : 65=63+2 ∧ 2*2<7 ∧ 3*2<7 ∧
    4*(3*18-49)*2<18*7 ∧ 630-2*154=322 ∧ 2*171=342 := by decide

#print axioms degree
#print axioms norms
#print axioms budget
end DoubleNineArithmetic
