import Init.Omega
namespace OddModeArithmetic

theorem excludedHubs : (List.range 3).all (fun i => i+12+8*14+6≤134) = true := by decide

theorem oneModeCandidates : (List.range 8).all (fun i=>
  let q:=i+1
  if 10*q+9*(11-q)+4*min 8 (14-q)≥136 then
    q∈ [5,6] && 2*(136-(99+q))>36+4*(11-q)
  else true) = true := by decide

theorem modeOrder (p m δ : Int) (hm : m≤80-δ) (hd : δ≥7-p) : m≤73+p := by omega

theorem tripleBound : (67+73+80 : Nat)<221 := by decide

#print axioms excludedHubs
#print axioms oneModeCandidates
#print axioms modeOrder
#print axioms tripleBound
end OddModeArithmetic
