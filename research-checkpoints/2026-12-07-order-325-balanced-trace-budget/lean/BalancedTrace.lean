import Lean
namespace BalancedTrace
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

def feasible (M g a k m : Nat) : Bool :=
  325*(2*m*k+(2*a-k)*a*M) ≤ 650*a*(9*(2*a-1)+(M-14)*g)+(M-9)*a*a*M

def check (M g a odd cap : Nat) : Bool :=
  (List.range (a*a+1)).all fun m =>
    m<2*a-1 || m%2!=(a*odd)%2 || !(feasible M g a (3-odd) m) || m≤cap

theorem trace32 (x y z : Nat) (total : x+y+z=324)
    (tr : 5*x+26*y+35*z=10554) (tr2 : 25*x+676*y+1225*z=353364) :
    x=7 ∧ y=64 ∧ z=253 := by omega

theorem trace36 (x y z : Nat) (total : x+y+z=324)
    (tr : 5*x+30*y+39*z=11784) (tr2 : 25*x+900*y+1521*z=439116) :
    x=6 ∧ y=72 ∧ z=246 := by omega

theorem row32 :
    check 35 7 10 1 84 && check 35 7 11 0 68 && check 35 7 11 1 0 &&
    (List.range 7).all (fun i=>check 35 7 (12+i) 0 0 && check 35 7 (12+i) 1 0) = true := by decide

theorem row36 :
    check 39 6 9 1 31 && check 39 6 10 0 24 && check 39 6 10 1 0 &&
    (List.range 6).all (fun i=>check 39 6 (11+i) 0 0 && check 39 6 (11+i) 1 0) = true := by decide

#print axioms feasible
#print axioms check
#print axioms trace32
#print axioms trace36
#print axioms row32
#print axioms row36
end BalancedTrace
