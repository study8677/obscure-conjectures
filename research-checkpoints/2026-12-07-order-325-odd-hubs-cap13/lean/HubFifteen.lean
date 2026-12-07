import Lean
namespace HubFifteen
def c2 (n : Nat) : Nat := n*(n-1)/2
def W (n t : Nat) : Nat := (n-t%n)*c2 (t/n)+(t%n)*c2 (t/n+1)
def check (H K B d : Nat) : Bool :=
  let s:=H-14-d
  (List.range (d+1)).all fun u =>
    (List.range (c2 d+1)).all fun e =>
      let x:=(B+14)/2-(91+2*s+13*d+u+e+c2 s)
      (14*d+u)^2>240*(3*d+2*e) ||
      x>d*s || W d (2*e)+W s x+u*(d-1)>(K-13)*c2 d+3*e
set_option maxRecDepth 10000 in
theorem bothRows : (List.range 12).all (check 33 14 678) &&
    (List.range 17).all (check 37 18 902) = true := by decide
#print axioms c2
#print axioms W
#print axioms check
#print axioms bothRows
end HubFifteen
