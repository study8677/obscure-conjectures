import Init.Omega
namespace StarBoundArithmetic

def leafCap (s : Nat) : Nat := s*(44-s)

theorem closedIntervals :
    (List.range 9).all (fun i =>
      let s:=i+36
      let a:=leafCap s
      a≤608 && 152*s*a<152*(8*s*(s-1))+a*a) = true := by decide

theorem signedBudget (s M A N : Int)
    (hs : 25≤s) (ha : 0≤A)
    (h : M=s*(44-s-A)+2*N) (hn : N≤3*A) :
    M≤s*(44-s) := by
  have hsa : 6*A≤s*A :=
    Int.mul_le_mul_of_nonneg_right (by omega) ha
  have he : s*(44-s-A)=s*(44-s)-s*A := by rw [Int.mul_sub]
  omega

theorem monotoneBound (s U M : Int) (hs : 25≤s)
    (hM : 0≤M) (hMU : M≤U) (hU : U≤608) :
    152*s*M-M*M≤152*s*U-U*U := by
  have hp : 0≤(U-M)*(152*s-U-M) :=
    Int.mul_nonneg (by omega) (by omega)
  simp only [Int.sub_mul, Int.mul_sub] at hp
  rw [Int.mul_comm U (152*s), Int.mul_comm M (152*s), Int.mul_comm U M] at hp
  omega

#print axioms leafCap
#print axioms closedIntervals
#print axioms signedBudget
#print axioms monotoneBound
end StarBoundArithmetic
