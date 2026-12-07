import Init.Omega
namespace SevereHighDegreeArithmetic

def c2 (n : Nat) : Nat := n*(n-1)/2

theorem cost :
  (List.range 12).all (fun i =>
    let d:=13+i
    let a:=1+d*(25-d)
    36*(a+d)<5*a*d)=true := by decide
theorem triangles :
  (List.range 9).all (fun i =>
    let s:=28+i
    let l:=44-s
    c2 (s-1)+3*l+c2 l+(if i=0 then s-4 else 0)<639+s)=true := by decide
theorem nonbip :
  (List.range 3).all (fun i => let d:=13+i; 15<d*(25-d))=true := by decide
theorem owners (a b : Int) (ha : 2≤a) (hb : 1≤b) (h : 26≤32-2*a-b) :
    a=2 ∧ b≤2 := by omega

#print axioms c2
#print axioms cost
#print axioms triangles
#print axioms nonbip
#print axioms owners
end SevereHighDegreeArithmetic
