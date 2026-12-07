import Init.Omega
namespace DenseBaseArithmetic

def ord (r p : Nat) : Nat := r*(r-1)/2-((r-p)*(r-11)+1)/2

theorem nonbipBudget :
    (List.range 20).all (fun r =>
      (List.range 6).all (fun p => ord (r+1) (p+1)≤5*(r+1)+14*(p+1))) = true := by decide

def dcap (a b p : Nat) : Nat :=
  ((List.range ((min p a)+1)).map (fun k =>
    k*b+(a-k)*min (if k==p then 8 else 9) b)).foldl max 0

theorem bipBudget :
    (List.range 33).all (fun v =>
      (List.range ((v+2)/2)).all (fun j =>
        let a:=j+1
        let b:=v+2-a
        5*a*b>36*(v+2) || (List.range 6).all (fun h =>
          let p:=h+1
          (v+2)*min 230 (min (dcap a b p) (dcap b a p))≤20*a*b+14*p*(v+2)))) =
      true := by decide

theorem siteCount :
    (List.range 47).all (fun v => (List.range 4).all (fun m =>
      (m+7)*(v+35-(m+7))>5*(v+35))) = true := by decide

theorem markQuota (m : Int) (h : 29*m≤175) : m≤6 := by omega

theorem twoStars :
    [34,35].all (fun s => 94*s*282 < 94*8*s*(s-1)+282*282) = true := by decide

theorem finalBudget : 9*(144+84)+14 < 230*9 := by decide

#print axioms ord
#print axioms nonbipBudget
#print axioms dcap
#print axioms bipBudget
#print axioms siteCount
#print axioms markQuota
#print axioms twoStars
#print axioms finalBudget
end DenseBaseArithmetic
