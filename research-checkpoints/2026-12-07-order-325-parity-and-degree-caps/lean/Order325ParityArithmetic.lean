import Init.Omega
namespace Order325ParityArithmetic

def C2 (n : Nat) : Nat := n*(n-1)/2
def check (H c s0 u0 : Nat) : Bool :=
  (List.range 5).all (fun i =>
    let s:=s0+2*i
    let l:=H+1-s
    let u:=if i==0 then 4 else if s≤u0 then 1 else 0
    C2 (s-1)+2*l+C2 l+u*(s-3)<(c+s-1)/2 &&
    3*(s+1)<5*(s-4))
theorem tables : check 33 678 17 21=true ∧ check 37 902 21 25=true := by decide
theorem costs :
  325*(1+3*17)<35*17*(1+2*17) ∧ 325*(1+3*21)<39*21*(1+2*21) ∧
  325*(2*20+1)<35*20*(20+1) ∧ 325*(2*18+1)<39*18*(18+1) := by decide
theorem connectorDistance : 9*19<15^2 ∧ 9*23<19^2 := by decide

#print axioms C2
#print axioms check
#print axioms tables
#print axioms costs
#print axioms connectorDistance
end Order325ParityArithmetic
