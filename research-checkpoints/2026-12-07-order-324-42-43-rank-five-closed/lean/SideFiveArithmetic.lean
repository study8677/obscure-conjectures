import Init.Omega

namespace SideFiveArithmetic

theorem residualTraceCut (s : Int) (hs : 27≤s)
    (h : 405*(2*s+85)+40*(324-5*(s+20))≤405*147) : False := by omega

theorem rankTwelve (m : Int) (hm : 63≤m) : 66-m < 6 := by omega

theorem rankEleven : (144*32-20*135-55*32 : Int)*4 < 20*32 := by decide

theorem oddQuarter (q : Int) (h : q%2=1) : q-4≤-1 ∨ q-4≥1 := by omega

theorem completeHost : (29 : Nat)*5=145 ∧ 29*9-136=125 ∧ 5*31-145=10 := by decide

def partitions (f n cap : Nat) : List (List Nat) :=
  match f with
  | 0 => if n==0 then [[]] else []
  | f+1 => if n==0 then [[]] else (List.range (min n cap)).flatMap fun j =>
      let m:=j+1
      (partitions f (n-m) m).map (m :: ·)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem onlyGroups :
    ((partitions 6 29 10).filter (fun p => (p.map (fun m=>m*(m-1)/2)).sum>=125)) =
      [[10,10,9]] := by decide

theorem YMixed (a b c : Nat) (ha : 9≤a) (hb : 9≤b)
    (h : a+b≤c) (hc : c≤10) : False := by omega

theorem altitudeMismatch : (10 : Nat)*3*5 > 4*2 := by decide

#print axioms residualTraceCut
#print axioms rankTwelve
#print axioms rankEleven
#print axioms oddQuarter
#print axioms completeHost
#print axioms partitions
#print axioms onlyGroups
#print axioms YMixed
#print axioms altitudeMismatch
end SideFiveArithmetic
