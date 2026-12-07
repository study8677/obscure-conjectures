import Init.Omega
namespace DensePetalArithmetic
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | a+1, b+1 => if b>a then 0 else choose a b + choose a (b+1)

def K (n j d : Nat) : Int :=
  ((List.range (j+1)).map fun i =>
    (if i%2=0 then 1 else -1) * (Int.ofNat (choose d i * choose (n-d) (j-i)))).sum

def f1 (d : Nat) (u : Int) : Int :=
  88*4*K 16 2 d + u*(7*K 16 1 d+7*K 16 15 d+6*K 16 16 d)

def f0 (d : Nat) (u : Int) : Int :=
  88*(31*(K 16 2 d+K 16 16 d)+(u-26)*K 16 1 d)

def fLeaf (d f : Nat) (u : Int) : Int :=
  let w:=1-2*(f:Int)
  u*w+(3*u-88+88*w)*K 15 1 d+88*K 15 2 d+u*(1+w)*K 15 15 d

def coreCheck : Bool :=
  (List.range 17).all (fun d => ([0,1]:List Int).all (fun g =>
    let u:=124*g-31*(17-2*(d:Int))-5
    if -88≤u && u≤88 then
      f1 d u≤ -2232 && f0 d u≤ -217*88 &&
      ([0,1]:List Nat).all (fun f => if f≤d && d-f≤15 then fLeaf (d-f) f u≤ -524 else true)
    else true))

theorem oneOwner :
  coreCheck=true ∧ f1 0 88=710*88 ∧ f0 0 88=4743*88 ∧ fLeaf 0 0 88=153*88 ∧
  (710*88 : Nat)<28*2232 ∧ 4743<27*217 ∧ 153*88<27*524 := by decide

def form (n d : Nat) (w : List (Nat × Int)) : Int :=
   (w.map fun (j,b) => b*K n j d).sum

def testRow (r : Nat) (diag cap : Int) (b l q : List (Nat × Int)) : Bool :=
  let n:=r-2
  let L:=20-(r:Int)
  (form n 0 b+form n 0 l+form n 0 q==diag) && diag<27*cap &&
  (List.range (n+1)).all (fun d=> ([0,1]:List Int).all (fun g =>
    let u:=4*g-r+2*d
    if -L≤u && u≤L then
      L^2*form n d b+L*u*form n d l+u*u*form n d q≤ -cap*L^2
    else true))

theorem multiOwner :
  testRow 15 663 25 [(2,5),(12,1)] [(1,20)] [] = true ∧
  testRow 16 1695 65 [(2,11),(12,2)] [(1,36)] [(14,8)] = true ∧
  testRow 17 153 7 [(2,1)] [(1,3),(15,3)] [] = true ∧
  testRow 18 153 7 [(2,1),(16,1)] [(1,2)] [] = true ∧
  testRow 19 153 7 [(2,1),(16,1)] [] [] = true ∧
  K 18 2 0=153 ∧ K 18 2 8= -7 ∧ K 18 2 10= -7 := by decide

#print axioms choose
#print axioms K
#print axioms f1
#print axioms f0
#print axioms fLeaf
#print axioms coreCheck
#print axioms oneOwner
#print axioms form
#print axioms testRow
#print axioms multiOwner
end DensePetalArithmetic
