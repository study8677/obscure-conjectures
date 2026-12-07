import Init.Omega
namespace TripleProfileArithmetic

theorem fullNegatives :
    (List.range 4).all (fun i => 2*(6-(i+1)) > 7-(i+1)) = true := by decide
theorem pairSumInt (D : Int) (h : 5≤D) : D+8*(8-D)≤29 := by omega
theorem cliqueSum (k : Int) (h : k≤5) : 4*k+2*(9-k)≤28 := by omega
theorem rank15Wedges : 5*10+20=70 ∧ 6*9+19=73 ∧
    7*4+2*5=38 ∧ 7*6+2*10=43+19 ∧ 2^2<3*2 := by decide
theorem tripleImpossible (a b c p : Int)
    (ha : a≤73) (hb : b≤73) (hc : c≤72+p) (hp : p≤4)
    (hs : 221≤a+b+c)
    (modes : p+(if a=73 then 3 else 2)+(if b=73 then 3 else 2)≤8) : False := by
  by_cases hA : a=73 <;> by_cases hB : b=73 <;> simp [hA,hB] at modes <;> omega

#print axioms fullNegatives
#print axioms pairSumInt
#print axioms cliqueSum
#print axioms rank15Wedges
#print axioms tripleImpossible
end TripleProfileArithmetic
