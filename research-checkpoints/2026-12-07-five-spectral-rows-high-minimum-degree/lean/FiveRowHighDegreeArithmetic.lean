import Init.Omega
namespace FiveRowHighDegreeArithmetic

def constant (n l h x y m : Int) : Int :=
  h^3+2*h*h+l*h-(x+y+m)*(h*h+h)+(x*y+x*m+y*m)*h-x*y*m+x*y*m/n
def lower (l h u : Nat) (c : Int) : Option Nat :=
  (List.range (h+1)).find? (fun j =>
    let q := c+Int.ofNat ((h-l)*j)
    q%2==0 && q≤Int.ofNat (j*(h-9)+(h-j)*u))

theorem constants :
  [constant 324 23 25 4 18 27,constant 324 31 34 3 27 36,
    constant 324 41 43 4 36 45,constant 325 32 33 5 26 35,
    constant 325 36 37 5 30 39] = [312,697,1280,678,902] := by decide
theorem bounds :
  [lower 23 25 8 312, lower 31 34 16 697, lower 41 43 27 1280,
    lower 32 33 20 678, lower 36 37 24 902] =
  [some 19,some 27,some 24,some 6,some 6] := by decide

#print axioms constant
#print axioms lower
#print axioms constants
#print axioms bounds
end FiveRowHighDegreeArithmetic
