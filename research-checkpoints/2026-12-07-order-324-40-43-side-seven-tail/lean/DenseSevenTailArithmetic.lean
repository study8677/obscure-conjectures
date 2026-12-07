import Init.Omega
namespace DenseSevenTailArithmetic

def failsDot (s A B m : Int) : Bool :=
  let v:=s+7
  5*(v-7*A-s*B)^2>(36*v-35*s)*((5-m)*v+(A-B)^2)

theorem tailCheck :
    (List.range 8).all (fun j =>
      let s:=68+j
      [(-1,3,4),(-2,3,5),(-1,4,5),(0,3,5)].all
        (fun (a,b,m)=>failsDot s a b m) && 2*s+5<225 &&
      7*(36*(s+7)-35*s)<30*(s+7)) = true := by decide

theorem upperTail :
    (List.range 7).all (fun j => failsDot (69+j) 5 0 5) = true := by decide

theorem borderlineCounts (x y z k : Int)
    (ht : x+y+z=94) (hb : y+2*z=85-7*k) (hr : x-z=72)
    (hz : 0≤z) : k=9 ∧ x≥72 := by omega

theorem markQuota (s k N : Int) (hs : 68≤s) (hk : 9≤k) (hn : N≤230) :
    s*k-N>376 := by
  have h : 68*9≤s*k := Int.mul_le_mul hs hk (by decide) (by omega)
  omega

#print axioms failsDot
#print axioms tailCheck
#print axioms upperTail
#print axioms borderlineCounts
#print axioms markQuota
end DenseSevenTailArithmetic
