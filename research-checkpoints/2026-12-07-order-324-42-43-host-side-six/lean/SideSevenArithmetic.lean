import Init.Omega

namespace SideSevenArithmetic

theorem trace_branch (s : Int) (hs : 23≤s) (h : 2*s+17*7≤147) : False := by omega

theorem norm_branch : (2 : Nat)<5 ∧ 3<5 ∧ 324-45*7=9 := by decide

theorem modes_branch : (30 : Nat)-2*(7-1)>13 ∧ (7 : Nat)-1+1>6 := by decide

#print axioms trace_branch
#print axioms norm_branch
#print axioms modes_branch
end SideSevenArithmetic
