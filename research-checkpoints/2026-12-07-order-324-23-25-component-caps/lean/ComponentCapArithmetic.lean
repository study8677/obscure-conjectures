import Init.Omega
namespace ComponentCapArithmetic
def wedges (n e : Nat) : Nat :=
  let k:=2*e/n
  let m:=2*e%n
  (n-m)*k*(k-1)/2+m*(k+1)*k/2

def check (r cap : Nat) : Bool :=
  (List.range (r+1)).all (fun j =>
    let n:=r-j
    if ((4:Int)-r+2*j)^2>(48-(r:Int))*(16-(r:Int)) then true else
    (List.range (min 23 (n*(n-1)/2)+1)).all (fun e=>
      wedges n e>43+min 23 (e+27*(16-r)/4) || j*n+e≤cap))

theorem oddBaseCaps :
    [(9,33),(10,39),(11,45),(12,52),(13,59),(14,66),(15,74),(16,80)].all
      (fun (r,cap)=>check r cap) = true := by decide

theorem residualCases :
    (List.range 16).all (fun j=>
      ((4:Int)-15+2*j)^2>3 || j==5 || j==6) = true := by decide

theorem fifteenEdgeCaps :
    (List.range 24).all (fun e=>
     (wedges 9 e>43+e || 6*9+e≤73) &&
     (wedges 10 e>43+e || 5*10+e≤73)) = true := by decide

theorem twinAug (d : Int) (h : 28≤2*(27-d)) : d≤13 := by omega

theorem starEquality : (8*18 : Nat)>103 := by decide

#print axioms wedges
#print axioms check
#print axioms oddBaseCaps
#print axioms residualCases
#print axioms fifteenEdgeCaps
#print axioms twinAug
#print axioms starEquality
end ComponentCapArithmetic
