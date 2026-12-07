import Init.Omega

namespace NonstarArithmetic

theorem modeQuota (s m n : Nat) (hs : s≤35) (hm : m≤84) (hn : n≤55)
    (ht : s+m+n=172) : s≥33 ∧ n≥53 ∧ m≥82 := by omega

theorem missingO11 (n : Nat) (hn : 53≤n) : 55-n<3 := by omega

theorem missingO14 : 2*(91-71) < (8 : Nat)+11*3 := by decide

theorem residualO11 :
    (List.range 3).all (fun j =>
      let s:=33+j
      let den:=100*(s+1)
      let D:=720*(s+1)-100*s-336*(s+1)-275*(s+1)
      2*D<den && 20*D<9*den) = true := by decide

theorem residualO14 : 2*(6480-875-2376-3150 : Nat)<900 := by decide

#print axioms modeQuota
#print axioms missingO11
#print axioms missingO14
#print axioms residualO11
#print axioms residualO14
end NonstarArithmetic
