import Init.Omega

namespace LargeBaseArithmetic

def ord (r p : Nat) : Nat := r*(r-1)/2-((r-p)*(r-11)+1)/2

theorem nonbipBudget :
    (List.range 16).all (fun r =>
      (List.range 6).all (fun p => 5*ord (r+1) (p+1)≤24*(r+1)+28*(p+1))) = true := by decide

def edgeCap (a b p : Nat) : Nat :=
   min (a*b) (min (min p a*b+(a-min p a)*min 9 b)
                  (min p b*a+(b-min p b)*min 9 a))

theorem bipBudget :
    (List.range 24).all (fun v =>
      (List.range ((v+2)/2)).all (fun i =>
        let a:=i+1
        let b:=v+2-a
        (List.range 6).all (fun p => 5*(v+2)*edgeCap a b (p+1)≤96*a*b+28*(p+1)*(v+2)))) =
      true := by decide

theorem codeCap (m : Int) (h : 91*m≥5*m*(m-1)) (hm : m≥28) : False := by
  have hi : 0 < m := by omega
  have h' : 5*(m-1)≤91 := by
    apply Int.le_of_mul_le_mul_left _ hi
    simpa [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using h
  omega

theorem totalBudget : 96*36+28*6*5 < (172 : Nat)*25 := by decide

#print axioms ord
#print axioms nonbipBudget
#print axioms edgeCap
#print axioms bipBudget
#print axioms codeCap
#print axioms totalBudget
end LargeBaseArithmetic
