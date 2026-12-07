import Lean
namespace OddHubs
def c2 (n : Nat) : Nat := n * (n-1) / 2
def W (n t : Nat) : Nat :=
  (n-t%n)*c2 (t/n) + (t%n)*c2 (t/n+1)
def test (s d : Nat) : Bool :=
  let N := 38-s
  (List.range (d+1)).all fun u =>
    (List.range (c2 d+1)).all fun e =>
      let x := (902+s-1)/2 - (c2 (s-1)+2*(N-d)+(s-2)*d+u+e+c2 (N-d))
      x > d*(N-d) || W d (2*e) + W (N-d) x + u*(d-1) > (20-s)*c2 d+3*e

set_option maxHeartbeats 1500000 in
theorem bounds17 :
    (List.range 14).all (test 17) = true := by decide
theorem bounds19 :
    (List.range 12).all (test 19) = true := by decide

theorem costGap :
    3*17*(1+2*17)>25*(1+3*17) ∧
    3*19*(1+2*19)>25*(1+3*19) := by decide

#print axioms c2
#print axioms W
#print axioms test
#print axioms bounds17
#print axioms bounds19
#print axioms costGap
end OddHubs
