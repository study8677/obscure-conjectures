import Init.Omega
namespace SideEightTraceArithmetic

def failsDot (s A B m : Int) : Bool :=
  let v:=s+8
  5*(v-8*A-s*B)^2 > (36*v-40*s)*((4-m)*v+(A-B)^2)

theorem safeDegreeTwo :
    (List.range 21).all (fun j =>
      [(-1,2,3),(-1,3,4),(-2,2,4),(0,2,4)].all (fun (a,b,m) =>
        failsDot (52+j) a b m)) = true := by decide

theorem boundedA :
    (List.range 5).all (fun j =>
      [(3,-1,4),(3,0,3),(3,1,4),(4,0,4)].all (fun (a,b,m) =>
        failsDot (68+j) a b m)) = true := by decide

theorem markContradiction (s k : Int) (hs : 68≤s) (hk : 9≤k) :
    s*k-172>304 := by
  have h : 68*9≤s*k := Int.mul_le_mul hs hk (by decide) (by omega)
  omega

theorem outsideOrder : 35+2*9 < (172 : Nat)-106 := by decide

#print axioms failsDot
#print axioms safeDegreeTwo
#print axioms boundedA
#print axioms markContradiction
#print axioms outsideOrder
end SideEightTraceArithmetic
