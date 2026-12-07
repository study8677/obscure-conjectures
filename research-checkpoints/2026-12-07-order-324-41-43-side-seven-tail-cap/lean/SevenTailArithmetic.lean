import Init.Omega
namespace SevenTailArithmetic

def failsDot (s A B : Int) : Bool :=
  let v:=s+7
  5*(v-7*A-s*B)^2>(36*v-35*s)*(A-B)^2

theorem tailCheck :
    (List.range 9).all (fun j =>
      let s:=70+j
      failsDot s (-1) 3 && failsDot s 4 0 && 2*s+5<167 &&
      7*(36*(s+7)-35*s)<30*(s+7)) = true := by decide

theorem markQuota (s k N : Int) (hs : 70≤s) (hk : 9≤k) (hn : N≤172) :
    s*k-N>456 := by
  have h : 70*9≤s*k := Int.mul_le_mul hs hk (by decide) (by omega)
  omega

#print axioms failsDot
#print axioms tailCheck
#print axioms markQuota
end SevenTailArithmetic
