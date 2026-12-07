import Init.Omega
namespace R6BaseArithmetic

def trim (r p : Nat) : Nat :=
 max (((r-p)*(r-11)+1)/2) ((r*(r-p-1)*(r-11)+2*(r-2)-1)/(2*(r-2)))

def cap (r p : Nat) : Nat :=
 let u:=min (r*(r-1)/2-trim r p) (min ((9*r+27*p)/2) (9*r))
 if p==1 then min u (max (5*(r-1)) ((9*r+min 11 r)/2)) else u

theorem ordinaryNonbip :
  (List.range 34).all (fun i=> (List.range 7).all (fun j=>
    let r:=i+3
    let p:=j+1
    20*cap r p≤91*r+274*p)) = true := by decide

theorem wordQuota (m : Int) (hm : m≥28) (h : 231*m≥9*m*(m-1)) : False := by
  have hmpos : 0 < m := by omega
  have h' : 9*(m-1)≤231 := by
    apply Int.le_of_mul_le_mul_left _ hmpos
    simpa [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using h
  omega

theorem totalBudget : (17*9*10+137*7+3*75 : Nat)<273*10 := by decide

#print axioms trim
#print axioms cap
#print axioms ordinaryNonbip
#print axioms wordQuota
#print axioms totalBudget
end R6BaseArithmetic
